// Launch interface (part 1): creates tasks (`write` of task rows under `taskRow`) and launches agents.
// `check` admits a launch against the reservation head, the run clock, account pacing, workspace disk and
// sealed plans; the permission layer (`levels`) sets the level a fresh grant carries. `act` runs permitted
// native work, landing, close and retire. Model and account still come from the caller's request (follow-up
// F). Imports only core.
import { execFile } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { join } from 'node:path';
import { mkdirSync, readFileSync } from 'node:fs';
import { isDeepStrictEqual as same } from 'node:util';
import {
  abandoned,
  approved,
  assigned,
  bootstrap,
  busy,
  canonical,
  conflict,
  digest,
  expired,
  hash,
  headChanged,
  incident,
  inode,
  integer,
  locked,
  ordered,
  plain,
  positive,
  receive,
  reportFolder,
  reportTemplate,
  requireThat,
  scopeOf,
  settled,
  sha256,
  taskShape,
  text,
  unknownHost,
  valid,
  windowSeconds,
} from './core.mjs';
const diskOverrun = Symbol('disk.cap');
const exhausted = window => window?.used_percent === 100;
const may = (task, states) => !task.hold && states.includes(task.state);
const windowShape = { fresh: true, cycle: text, resets_at: Number.isFinite };
const oid = value => typeof value === 'string' && /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/.test(value);
const treeMatches = (snapshot, tree, measured = false) =>
  snapshot?.tree === tree && (!measured || sha256(snapshot?.map));
function meter({ usage, now }, account, name) {
  const window = usage?.result?.accounts?.find?.(row => row.account_id === account)?.meter?.windows?.[name];
  if (
    valid(windowShape, window) &&
    window.current === true &&
    ordered(window.cycle_started_at, window.observed_at, now) &&
    now < window.resets_at &&
    window.resets_at - window.observed_at <= windowSeconds[name] &&
    ordered(0, window.used_percent, 100)
  )
    return window;
}
const openRun = list => (list.at(-1)?.end === undefined ? list.at(-1) : undefined);
const mark = (history, n, event = history[n - history[0]?.seq]) =>
  event && [event.seq, event.session_id, event.at];
const recoverable = value => plain(value) && same(value, JSON.parse(JSON.stringify(value)));
function incarnations(history, latest, observed) {
  const runs = new Map([...latest.keys()].map(id => [id, []])),
    last = new Map();
  for (const { session_id: id, provider, kind, at, seq, detail, source } of history) {
    const list = runs.get(id),
      open = list && openRun(list),
      window = [detail?.start, detail?.start_latest];
    if (!list) continue;
    if (typeof provider !== 'string' || !String(latest.get(id).account).startsWith(provider + ':')) return;
    if (!ordered(at, observed)) return;
    if (source === 'supervisor') {
      if (kind === 'run_started') {
        if (open?.window || !ordered(...window)) return;
        if (open) open.window = window;
        else list.push({ window, seq });
      } else if (kind === 'run_ended' && open) open.end = at;
      continue;
    }
    if (at < (last.get(id) ?? at)) return;
    last.set(id, at);
    if (open)
      open.idle = ['session_started', 'session_ended', 'turn_started', 'compacted'].includes(kind)
        ? undefined
        : ['idle', 'turn_completed'].includes(kind)
          ? (open.idle ?? at)
          : open.idle;
    if (kind === 'session_started' && !['compact', 'clear'].includes(detail?.source)) {
      if (!['startup', 'resume'].includes(detail?.source) || open?.hook !== undefined) return;
      if (open) open.hook = at;
      else list.push({ hook: at, seq });
    } else if (kind === 'session_ended' && detail?.reason !== 'clear') {
      if (!text(detail?.reason) || !detail.reason.trim() || !(open ?? list.at(-1)?.window)) return;
      if (open) open.end = at;
    }
  }
  return runs;
}
function spend(grants, runs, t, closed) {
  const total = new Map();
  for (const [id, list] of runs) {
    const owned = grants.filter(grant => grant.id === id);
    for (const { hook, window, end, seq } of list) {
      if (closed && !(end <= t)) continue;
      let from = window && !ordered(window[0], hook, window[1]) ? window[0] : hook;
      for (let k = owned.findLastIndex(grant => grant.cut.cursor < seq); k < owned.length; k++) {
        const to = Math.min(Math.max(owned[k + 1]?.at ?? Infinity, from), end ?? t, t);
        if (k >= 0 && to > from) {
          const grant = owned[k],
            key = grant.binding ? grant : grant.row;
          total.set(key, (total.get(key) ?? 0) + to - from);
        }
        from = Math.max(from, to);
      }
    }
  }
  return total;
}
const bookGrants = rows =>
  rows.flatMap(row =>
    (
      row.shadow?.grants ??
      Object.entries(row.shadow?.owned ?? {}).map(([id, { account, at, after, epoch }]) => ({
        id,
        account,
        at,
        cut: { cursor: after, epoch },
      }))
    ).map(grant => ({ ...grant, row })),
  );
function clock(bindings, task, previous, { state, events, now }) {
  const { snapshot, sessions } = state?.result ?? {};
  const { cursor, events: history, cut } = events?.result ?? {};
  const observed = snapshot?.observed_at,
    epoch = cut?.epoch,
    dropped = cut?.dropped,
    first = +cut?.oldest?.seq || 1;
  if (
    !text(epoch) ||
    snapshot?.fresh !== true ||
    snapshot.current !== true ||
    !ordered(observed, now) ||
    now < previous.at ||
    !valid({ gap: false, more: false }, events?.result) ||
    !Array.isArray(history) ||
    (history.at(-1)?.seq ?? 0) !== cursor ||
    !Array.isArray(sessions) ||
    (dropped !== null && dropped?.through_seq !== first - 1) ||
    history.some((event, index) => event.seq !== index + first)
  )
    return;
  const grants = bindings.filter(grant => !grant.receipt);
  for (const { row, cut } of grants) if (!row.shadow.grants) cut.event = mark(history, cut.cursor);
  const gaps = cut?.open_gaps;
  if (
    !Array.isArray(gaps) ||
    [...gaps, ...history.filter(event => event.kind === 'run_gap').map(event => event.detail)].some(
      gap =>
        gap?.covered_by == null &&
        grants.some(
          grant =>
            (gap?.account_id ?? grant.account) === grant.account &&
            (gap?.session_id ?? grant.id) === grant.id &&
            !ordered(gap?.to, grant.at),
        ),
    )
  )
    return;
  const latest = new Map(
    grants.sort((a, b) => a.cut.cursor - b.cut.cursor || a.at - b.at).map(grant => [grant.id, grant]),
  );
  const roster = new Map();
  for (const session of sessions) {
    if (!text(session?.id) || roster.has(session.id)) return;
    roster.set(session.id, session);
  }
  const runs = incarnations(history, latest, observed);
  if (
    !runs ||
    !grants.every(
      ({ cut }) =>
        cut?.epoch === epoch &&
        ordered(first - 1, cut.cursor, cursor) &&
        same(cut.event, mark(history, cut.cursor)),
    ) ||
    ![...runs].every(([id, list]) => {
      const open = openRun(list),
        session = roster.get(id);
      return open
        ? session?.availability === 'running' &&
            session.account_id === latest.get(id).account &&
            ((Number.isFinite(open.hook) && session.active_since === open.hook) ||
              ordered(open.window?.[0], session.active_since, open.window?.[1]))
        : !session || session.availability === 'stopped';
    })
  )
    return;
  const legacy = previous.owned && Object.values(previous.owned);
  if (
    legacy &&
    ((spend(grants, runs, previous.at, true).get(task) ?? 0) < (previous.completed ?? 0) ||
      (spend(grants, runs, previous.at).get(task) ?? 0) <
        task.declaration.size - Math.min(...legacy.map(claim => claim.remaining)))
  )
    return;
  return { epoch, runs, latest, roster, amounts: spend(grants, runs, now) };
}
const checksPassed = (gate, sha, checks) =>
  Boolean(
    sha &&
    gate?.sha === sha &&
    valid({ passed: Array.isArray }, gate) &&
    Array.isArray(checks) &&
    checks.length &&
    checks.every(check => gate.passed.includes(check)),
  );
const planUnavailable = Symbol('plan-evidence');
function planMatches(plan, actor, brief, scope) {
  if (plan === null) return true;
  const { seal, rulings, head } = plan ?? {};
  if (
    !text(head?.writer) ||
    !sha256(head.position) ||
    !text(brief) ||
    !Array.isArray(seal) ||
    seal[0] !== 'plan' ||
    !sha256(seal[4]) ||
    !Array.isArray(rulings)
  )
    return false;
  const positions = Array.from(rulings, ruling => ruling?.[1] === actor.lead && ruling[0]);
  const verdict = positions.length ? ['CHANGES', positions.map((_, i) => [seal[4], i])] : ['APPROVE'];
  return (
    positions.every(sha256) &&
    new Set(positions).size === positions.length &&
    same(seal.slice(5), verdict) &&
    scope === digest([scopeOf(actor), hash(brief), seal, positions])
  );
}
// Permission layer. A task's tier selects its privilege level, and a fresh grant carries that level for the
// launch to apply. NAME and ISSUE are the task's own and paths are under the workspace. A tier without a row
// is `agent`; a later level is one more row.
const agent = {
  runAs: 'agent',
  directory: 'worktrees/NAME',
  writable: [reportTemplate, 'cache/scratch/NAME', 'feedback/lead/inbox/NAME.txt'],
};
const levels = { __proto__: null, 1: agent, 2: agent, 3: agent };
function admission(
  task,
  rows,
  { now, pricedAt = now, request: { account, scope, brief }, actor, source, policy, queueEligible },
  head,
  occupied,
  remaining,
  windows,
  session,
  running,
) {
  const { declaration } = task;
  if (!may(task, ['declared', 'running'])) return 'held';
  if (!approved(task, rows.get(source?.approval)) || !declaration.scope || !same(scope, declaration.scope))
    return 'scope';
  if (
    declaration.tree !== undefined &&
    (!declaration.target ||
      source?.target !== declaration.target ||
      source.hull?.verdict !== 'pass' ||
      !treeMatches(source.hull.candidate, declaration.tree) ||
      !treeMatches(source.hull.base, source.target) ||
      !checksPassed(source.gate, declaration.sha, declaration.checks))
  )
    return 'evidence';
  if (!planMatches(source?.plan, actor, brief, scope)) return planUnavailable.description;
  const { operator, revert, coverage, queued } = head;
  if (
    occupied >= policy.slots ||
    remaining <= 0 ||
    (session && session.availability !== 'stopped') ||
    (occupied >= 6 &&
      (revert?.at >= operator || (queued && queueEligible !== true) || (occupied > 6 && coverage === 'lost')))
  )
    return 'reservation';
  const pacing = policy.accounts?.[account]?.windows;
  const { id: review, rate } = declaration.rateReview ?? {},
    usage = [...windows.values()];
  if (!usage.length || !review || !positive(rate) || !ordered(pricedAt, now)) return 'unknown-policy';
  if (usage.includes(undefined)) return 'unknown-window';
  if (usage.some(exhausted)) return 'exhausted';
  let underuse = false;
  for (const [name, window] of windows) {
    const pace = pacing?.[name];
    if (!pace || pace.cycle !== window.cycle || !ordered(0, pace.baseline, window.used_percent))
      return 'unknown-policy';
    const horizon = pace.until - now;
    if (horizon <= 0) return 'unknown-policy';
    const [low, high, quota, lowerError, upperError] = pace.edges;
    const charge = ([rate, left], since = now) => (rate * (Math.min(horizon, left) + now - since)) / 3600;
    const gross =
        pace.gross ??
        [...running].reduce((sum, [row, pair]) => sum + (row !== task && charge(pair, pricedAt)), 0),
      own = charge([rate, remaining]);
    if (!ordered(0, gross)) return 'unknown-policy';
    if (quota !== undefined) {
      const spent = window.used_percent - pace.baseline,
        projected = spent + gross + own;
      const bp = value => Math.sign(value) * Math.round((Math.abs(value) / quota) * 10000);
      // An idle account with quota left always admits one launch.
      if (bp((pace.gross === undefined && !running.size ? spent : projected) + upperError) > high)
        return 'pacing';
      underuse ||= bp(projected + lowerError) < low;
      continue;
    }
    const cost = window.used_percent + gross + own;
    if (cost > high) return 'pacing';
    underuse ||= cost < low;
  }
  return underuse ? 'underuse' : 'admit';
}
const undecided = (reason, { stop = null, grants = [] } = {}) => ({ reason, spent: null, stop, grants });
const grantRecord = ({ row, ...grant }) => grant;
const replayGrant = grant => ({ reason: 'existing-grant', grants: [grantRecord(grant)] });
const dispatchRefused = reason => ({ reason, grants: [] });
function recordRefusal(task, entries, shadow = task?.shadow) {
  if (task?.declaration.defects && !shadow?.refused && !bookGrants([{ shadow }]).length)
    return entries.push({ ...task, shadow: { ...shadow, refused: true } });
}
function check(
  request,
  { book: { rows, records, stageOnce }, peers, actor, decision, task },
  entries,
  input,
) {
  if (!task) return { reason: 'unknown-task' };
  const previous = task.shadow ?? {},
    { refused } = previous;
  const hold = reason => undecided(reason, request ? { stop: previous.stop } : previous);
  if (!peers) return hold('unknown-clock');
  const bindings = bookGrants([...records, ...peers]),
    ids = Map.groupBy(bindings, grant => grant.id);
  let binding, retry;
  if (request) {
    if (!text(request.id) || !/^[a-z0-9][\w-]*$/i.test(request.id) || !recoverable(request))
      return hold('reservation');
    binding = digest([scopeOf(actor), task.declaration, request], canonical);
    const matches = ids.get(request.id);
    if (matches) {
      [retry] = matches;
      if (matches.length !== 1 || retry.row !== task || retry.binding !== binding) {
        recordRefusal(task, entries);
        return dispatchRefused('reservation');
      }
      if (retry.receipt) return replayGrant(retry);
    }
    if ([...ids].some(([id, grants]) => !text(id) || grants.length > 1)) return hold('unknown-clock');
    if (
      !valid(
        {
          operator: integer,
          revert: value => value === null || valid({ at: integer }, value),
          coverage: value => ['healthy', 'lost'].includes(value),
          queued: value => typeof value === 'boolean',
        },
        decision,
      )
    )
      return hold('unknown-policy');
  }
  if (!input) return input === undefined ? input : hold('unknown-policy');
  const { now, policy } = input,
    { size, accounts } = task.declaration;
  if (!positive(size)) return { reason: 'unknown-size' };
  const model = clock(bindings, task, previous, input);
  if (!model) return hold('unknown-clock');
  const { runs, latest, roster, amounts } = model;
  if (request)
    for (const { id, availability, visitor } of roster.values()) {
      if (availability !== 'stopped' && !latest.has(id) && (visitor !== true || ids.has(id)))
        return hold('unknown-clock');
    }
  const windows = account => new Map(accounts?.[account]?.map(name => [name, meter(input, account, name)]));
  const kept = bindings.filter(grant => grant.row === task);
  const spentBy = row =>
    bindings.reduce(
      (sum, grant) => sum + ((grant.row === row && (grant.spent ?? amounts.get(grant))) || 0),
      amounts.get(row) ?? 0,
    );
  const spent = spentBy(task);
  const remaining = Math.max(0, size - spent);
  const occupied = latest.size;
  const dispositions = input.dispositions;
  for (const [id, receipt] of dispositions instanceof Map ? dispositions : []) {
    const grant = latest.get(id),
      list = runs.get(id);
    if (grant?.row !== task || !grant.binding) continue;
    if (
      !openRun(list) &&
      receipt?.binding === grant.binding &&
      recoverable(receipt) &&
      (receipt.kind === 'terminal' ||
        (receipt.kind === 'no-effect' &&
          receipt.fenced === true &&
          !list.some(run => run.seq > grant.cut.cursor)))
    ) {
      Object.assign(grant, { receipt, spent: amounts.get(grant) ?? 0 });
      latest.delete(id);
    }
  }
  const own = kept.filter(grant => latest.get(grant.id) === grant);
  const depleted = own.some(grant => [...windows(grant.account).values()].some(exhausted));
  const stop = previous.stop ?? (spent >= 2 * size ? 'twice-size' : depleted ? 'exhausted' : null);
  const verdict =
    request && !retry?.receipt
      ? stop
        ? 'stop-pending'
        : admission(
            task,
            rows,
            { ...input, request, actor },
            decision,
            latest.size - (retry ? 1 : 0),
            remaining,
            windows(request.account),
            roster.get(request.id),
            new Map(
              [...latest.values()]
                .filter(grant => grant !== retry && grant.account === request.account)
                .map(
                  ({
                    row,
                    row: {
                      declaration: { rateReview, size },
                    },
                  }) => [row, [rateReview?.rate, size - (spentBy(row) % size)]],
                ),
            ),
          )
      : 'observed';
  const admitted = verdict === 'admit' || verdict === 'underuse',
    fresh = admitted && !retry;
  for (const { id, account } of own) {
    const at = openRun(runs.get(id))?.idle,
      session = roster.get(id);
    if (
      session?.activity !== 'idle' ||
      !['idle', 'turn_ended'].includes(session.live_activity?.state) ||
      !may(task, ['running']) ||
      !Number.isFinite(at) ||
      now - at < policy.stallSeconds ||
      [...windows(account).values()].some(window => !window || exhausted(window))
    )
      continue;
    stageOnce(entries, incident(task, ['stall', id, at], { reason: 'stall', session: id, at }));
  }
  const grants = kept.map(grantRecord);
  if (fresh) {
    const { events, cursor } = input.events.result,
      event = mark(events, cursor);
    grants.push({
      id: request.id,
      account: request.account,
      binding,
      intent: request,
      level: levels[task.declaration.tier] ?? agent,
      revision: decision.revision,
      at: now,
      pricedAt: input.pricedAt ?? now,
      underuse: verdict === 'underuse',
      cut: { epoch: model.epoch, cursor, ...(event && { event }) },
    });
  }
  const shadow = { at: now, grants, stop, ...(!grants.length && refused && { refused }) };
  if (
    !(request && recordRefusal(task, entries, shadow)) &&
    (entries.length ||
      ((fresh || latest.size < occupied || stop !== (previous.stop ?? null) || !request) &&
        !same(previous, shadow)))
  )
    entries.push({ ...task, shadow });
  if (retry) return admitted || retry.receipt ? replayGrant(retry) : dispatchRefused(verdict);
  return {
    reason: admitted ? 'admit' : verdict,
    underuse: verdict === 'underuse',
    spent,
    atSize: remaining === 0,
    stop,
    grants: request ? (fresh ? grants.slice(-1) : []) : grants,
  };
}
/** Proves a landing from Hull's receipt, the declared paths and the positive budget deltas. */
export function landingEvidence(d, hull, base, tree) {
  if (
    hull?.verdict !== 'pass' ||
    !treeMatches(hull.base, base, true) ||
    !treeMatches(hull.candidate, tree, true) ||
    !Array.isArray(d.paths) ||
    Object.getPrototypeOf(hull.deltas ?? []) !== Object.prototype ||
    !hull.paths.every(path => path !== '.hull/score.json' && d.paths.includes(path))
  )
    return false;
  if (!Object.keys(hull.deltas).length || !d.components.every(name => Object.hasOwn(hull.deltas, name)))
    return false;
  return Object.entries(hull.deltas).every(([name, delta]) =>
    ['total', 'production', 'tests'].every(
      key =>
        Number.isSafeInteger(delta?.[key]) &&
        (d.components.includes(name) ? delta[key] <= (d.positive?.[name]?.[key] ?? 0) : delta[key] === 0),
    ),
  );
}
async function hullProof(cwd, candidate, expected, result, declaration, signal) {
  const run = (bin, args) =>
    new Promise((resolve, reject) =>
      execFile(bin, args, { cwd, signal }, (error, stdout) => (error ? reject(error) : resolve(stdout))),
    );
  const rev = async ref => (await run('git', ['rev-parse', '--verify', ref])).trim();
  try {
    const checker = fileURLToPath(new URL('../.hull/hull.mjs', import.meta.url));
    if (hash(readFileSync(checker)) !== declaration.checker || (await rev('HEAD^{commit}')) !== candidate)
      return false;
    const hull = JSON.parse(await run(process.execPath, [checker, 'check', '--base', expected]));
    return (
      (await rev('HEAD^{commit}')) === candidate &&
      landingEvidence(
        declaration,
        hull,
        await rev(expected + '^{commit}^{tree}'),
        await rev(result + '^{commit}^{tree}'),
      )
    );
  } catch {
    return false;
  }
}
async function authorize(task, rows, input, native) {
  if (input.kind === 'retire') {
    const { id, owner } = task,
      plan = await native.preservation(id, owner);
    if (owner && valid({ task: id, owner }, plan) && assigned(plan, input))
      return { ...plan, kind: 'retire' };
    return;
  }
  const review = rows.get(input.review);
  if (task.state !== 'reviewed' || !approved(task, review)) return;
  const { declaration: d } = task;
  if (input.kind === 'close')
    return !d.sha && sha256(input.artifact) && input.artifact === review.artifact
      ? input.artifact
      : undefined;
  const { expected, result } = review;
  if (
    !d.ref ||
    !native.cwd ||
    !oid(expected) ||
    !oid(result) ||
    expected === result ||
    (await native.target(d.ref)) !== expected ||
    !checksPassed(await native.gate(result), result, d.checks) ||
    !(await hullProof(native.cwd, d.sha, expected, result, d, native.signal))
  )
    return;
  return { kind: 'land', ref: d.ref, expected, result };
}
function workspaceDisk(disk, root, source) {
  try {
    const { boot, now, sample } = disk.read();
    if (
      [root, source, boot].every(text) &&
      valid({ root, source, boot, complete: true, bytes: integer }, sample) &&
      ordered(0, sample.startedAt, sample.finishedAt, now) &&
      sample.finishedAt - sample.startedAt < 45 &&
      now - sample.startedAt < 180
    )
      return sample.bytes > 50 * 2 ** 30 ? diskOverrun : undefined;
  } catch {}
  return unknownHost;
}
/** Checks a task row: only the lead creates it, with a report folder no other task holds; its declaration is
 * frozen, terminal states need a receipt. */
export function taskRow(row, prior, actor, root, records) {
  requireThat(
    row.kind === 'task' &&
      actor.role === 'lead' &&
      row.id === actor.task &&
      row.owner === actor.worker &&
      row.parent === undefined,
  );
  const folder = !prior && reportFolder(row.declaration);
  if (
    !valid(taskShape, row) ||
    (prior
      ? !same(prior.declaration, row.declaration)
      : !folder || records.some(other => other.kind === 'task' && reportFolder(other.declaration) === folder))
  )
    throw Error('invalid task declaration or state');
  if (
    row.state !== prior?.state &&
    ['landed', 'closed'].some(state => state === row.state || state === prior?.state)
  )
    throw Error('terminal state requires an action receipt');
  requireThat(row.state !== 'reviewed' || prior?.state === 'reviewed');
}
/** Returns the launch verbs over its scoped engine and the host calls launch makes. */
export function launch(e, { root, disk, observe, native: bridge, permits }) {
  const { root: diskRoot, source } = disk ?? {};
  const { enter, edit, transaction } = e.as('launch', taskRow);
  // Maps check's outcome to a reason: retry symbols hold, and a late admit carries its trace.
  const settle = (result, trace, late) => {
    if (trace.disposition)
      setImmediate(async () => {
        try {
          await disk?.refresh?.();
        } catch {}
      });
    if (result === headChanged) return undecided('unknown-policy');
    if (trace.disposition)
      return {
        reason:
          result === expired ? 'unknown-deadline' : result === busy ? 'unknown-book' : result.description,
      };
    if (typeof result === 'symbol') return { reason: result.description };
    if (result.reason === 'admit' && (late || trace.syncError)) result.trace = { ...trace, late };
    return result;
  };
  return {
    /** Creates or updates the actor's task row under `taskRow`. */
    write: (expected, row, successor) =>
      transaction('write', [expected, row, successor], (input, book) => book.write(...input)),
    /** Admits, observes or replays a launch for task `id`; a fresh grant carries its tier's level. */
    check: (id, request) =>
      enter(
        'check',
        context => {
          const frozen = structuredClone(request);
          const attempt = (refusal, retried) =>
            edit(
              'check',
              [id, frozen],
              async (
                [, request],
                book,
                actor,
                _live,
                { head: { decision }, peers, fence, signal, authority },
              ) => {
                const entries = [],
                  view = { book, actor, decision, task: book.rows.get(id), peers: await peers() };
                let result = refusal ?? check(request, view, entries);
                if (refusal) recordRefusal(view.task, entries);
                if (!result) {
                  const { policy } = bootstrap(root, decision.cut, decision.roster);
                  const slot = join(root, 'observe.lock');
                  mkdirSync(slot, { recursive: true, mode: 0o700 });
                  const release = await locked(slot, inode(slot));
                  if (!release) throw unknownHost;
                  let observed;
                  try {
                    context.timely();
                    observed = structuredClone(
                      await observe(
                        structuredClone(actor),
                        structuredClone(request),
                        signal,
                        structuredClone(decision),
                      ),
                    );
                  } finally {
                    release();
                  }
                  context.timely();
                  const input = sha256(decision.revision) &&
                    observed?.revision === decision.revision && { ...observed, policy };
                  result = check(request, view, entries, input);
                  const admitted = result.reason === 'admit',
                    pending = result.reason === 'existing-grant' && !result.grants[0].receipt;
                  if (admitted || pending)
                    await fence(() => {
                      const { plan } = input.source,
                        reason = (admitted || plan) && workspaceDisk(disk, diskRoot, source);
                      if (plan) {
                        let position;
                        try {
                          position = authority.planHead();
                        } catch {}
                        if (!same(position, plan.head)) throw planUnavailable;
                      }
                      return reason;
                    }, !entries.length);
                }
                if (entries.length) await book.save(entries);
                return result;
              },
              context,
            ).catch(error => {
              if (error === diskOverrun || error === planUnavailable) return attempt(error, retried);
              if (!retried && (error === headChanged || error.message === conflict))
                return attempt(refusal, true);
              throw error;
            });
          return attempt();
        },
        settle,
      ),
    /** Runs one permitted action (work, land, close, retire) at most once, keyed by action id. */
    act: (id, actionId, input) =>
      transaction(
        'act',
        [id, actionId, input],
        async (
          [id, actionId, snapshot],
          { rows, save },
          actor,
          live,
          { cwd, signal, condition, barrier, renew, trace },
        ) => {
          const { kind } = snapshot ?? {};
          const replay = actor.role === 'replay',
            issuer = replay ? actor.issuer : actor.subject;
          const protectedAction = ['land', 'close', 'retire'].includes(kind);
          requireThat(
            id === actor.task &&
              actionId === actor.action &&
              text(actionId) &&
              actor.operation === kind &&
              (protectedAction ? actor.role === 'lead' || replay : kind === 'work') &&
              [issuer, actor.turn, actor.grant].every(text),
          );
          const task = rows.get(id);
          requireThat(task?.kind === 'task', 'task unavailable');
          const actions = task.actions ?? [],
            action = actions.find(action => action.id === actionId);
          if (kind === 'work' && snapshot.question !== undefined) {
            const question = rows.get(snapshot.question);
            requireThat(settled(question));
            snapshot.choice = question.resolution;
          }
          const key = [...scopeOf(actor), 'act', actionId],
            inputHash = digest(snapshot);
          const grant = [issuer, actor.worker, kind, actor.turn, actor.grant, actor.legacy ?? null];
          requireThat(!replay || action);
          if (action && action.grant === null) return;
          requireThat(
            action
              ? same(action.grant, grant) && (!action.key || same(action.key, key))
              : actor.legacy === undefined,
          );
          let intent = action ?? { id: actionId, key, grant, digest: inputHash, input: snapshot };
          requireThat(intent.digest === inputHash, 'action input changed');
          if (abandoned(intent)) return 'refused';
          const terminal = receipt => kind !== 'retire' || (intent.plan && receipt === digest(intent.plan));
          if (intent.receipt != null) return terminal(intent.receipt) ? intent.receipt : undefined;
          const adapter = bridge(actor);
          const call = async (method, step, ...args) => {
            await live();
            const binding = { key: [...key, ...step], digest: inputHash, grant };
            return receive(adapter[method](structuredClone(binding), ...args, signal), binding);
          };
          const permit = async () => requireThat(await permits(structuredClone(grant), [...key], inputHash));
          const submit = async (step, plan) => {
            await permit();
            await barrier();
            return call('submitOnce', step, structuredClone(plan), condition);
          };
          const native = {
            cwd,
            signal,
            target: ref => call('target', ['target', ref], ref),
            gate: sha => call('gate', ['gate', sha], sha),
            preservation: (id, owner) => call('preservation', ['preservation'], id, owner),
          };
          const update = (entry, state = task.state) =>
            save(
              [
                {
                  ...task,
                  state,
                  actions: action
                    ? actions.map(item => (item === action ? entry : item))
                    : [...actions, entry],
                },
              ],
              kind === 'close',
            );
          if (
            protectedAction &&
            actions.some(
              item => item !== action && item.plan != null && item.receipt == null && !abandoned(item),
            )
          )
            return;
          let receipt = action ? await call('lookup', []) : null;
          if (receipt === null) {
            if (task.hold) throw Error('work held');
            await permit();
            const plan = action
              ? intent.plan
              : protectedAction
                ? await authorize(task, rows, snapshot, native)
                : undefined;
            if (protectedAction && !plan) return 'refused';
            if (kind === 'close') {
              await update({ ...intent, receipt: plan }, 'closed');
              return plan;
            }
            if (!action) {
              if (plan) intent = { ...intent, plan };
              await update(intent);
            }
            if (kind === 'retire') {
              await barrier();
              trace.retire = key;
              if ((await submit(['stop'], plan)) !== plan.generation) return;
            }
            receipt = await submit([], plan ?? intent.input);
          }
          if (receipt == null) return receipt;
          if (!terminal(receipt)) return receipt === 'refused' ? receipt : undefined;
          const landed = kind === 'land' && receipt !== 'refused';
          if (
            landed &&
            (receipt !== intent.plan.result || (await native.target(intent.plan.ref)) !== receipt)
          )
            return;
          return renew(async (_, current, reader) => {
            requireThat(same(reader, actor));
            const row = current.rows.get(id),
              saved = row?.actions?.find(item => item.id === actionId);
            if (
              !saved ||
              !same(saved, { ...intent, ...(saved.receipt != null && { receipt: saved.receipt }) })
            )
              return;
            if (saved.receipt != null) return same(saved.receipt, receipt) ? receipt : undefined;
            await current.save(
              [
                {
                  ...row,
                  state: landed ? 'landed' : row.state,
                  actions: row.actions.map(item => (item === saved ? { ...saved, receipt } : item)),
                },
              ],
              true,
            );
            return receipt;
          });
        },
      ),
  };
}
