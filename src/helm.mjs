// Helm: the shadow coordinator, three parts over one engine.
// - Launch interface: creates tasks and launches agents. `check` admits a launch against the reservation
//   head, the run clock, account pacing, workspace disk and sealed plans; the permission layer (`levels`)
//   sets the level a fresh grant carries. `act` runs permitted native work, landing, close and retire. Model
//   and account still come from the caller's request (follow-up F).
// - Task-list manager: the owner book and the engine every verb runs in (authenticate, lock, stage, fence,
//   rename, sync, deadlines), legacy import, peer books and the row rules for promise, question and decision
//   rows. Verbs: read, write, hold, release, expire.
// - Agent steering: what helm reads from a running agent and how it answers. `stop` captures a Stop reply
//   into incidents and HOLD; `judge` settles the shadow judge.
// Seams: check's reservation-head binding is launch state the engine hosts, and `read` derives a defect's
// holder from launch fields, read-only.
import { execFile, spawn } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import { once } from 'node:events';
import {
  closeSync,
  constants,
  fstatSync,
  fsync,
  lstatSync,
  mkdirSync,
  openSync,
  readdirSync,
  readFile,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFile,
} from 'node:fs';
import { basename, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual as same, promisify } from 'node:util';
const unknownHost = Symbol('unknown-host'),
  diskOverrun = Symbol('disk.cap');
const expired = Symbol('deadline expired'),
  busy = Symbol('book busy');
const retries = [expired, busy, unknownHost],
  conflict = 'revision conflict',
  unavailable = { unavailable: true };
const budgets = {
  write: 300,
  expire: 300,
  hold: 300,
  release: 300,
  read: 500,
  check: 500,
  stop: 500,
  judge: 1000,
  act: 1000,
};
async function locked(path, identity, run, signal) {
  if (signal?.aborted) throw expired;
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  const worker = run === undefined;
  let status;
  try {
    const stat = fstatSync(fd);
    requireThat(
      (worker ? stat.isDirectory() : regular(stat)) && same(identity, fileIdentity(stat)),
      'host lock replaced',
    );
    const child = spawn('flock', ['-xn', '-E', '75', '3'], {
      signal,
      stdio: ['ignore', 'ignore', 'ignore', fd],
    });
    [status] = await once(child, 'exit').catch(error => {
      throw signal?.aborted ? expired : error;
    });
    if (signal?.aborted) throw expired;
    // Reserve 2 ms for rename and unlock.
    if (status === 0) return worker ? () => closeSync(fd) : run(performance.now() + 23);
    requireThat(status === 75, 'host lock unavailable');
    if (!worker) throw busy;
  } finally {
    if (!worker || status !== 0) closeSync(fd);
  }
}
const reference = /\b(task|promise|question|decision|incident):[\w-]+(?:\.[\w-]+)*/g;
const operatorHold = /(?<![\p{L}\p{M}\p{N}])HOLD(?![\p{L}\p{M}\p{N}])/iu;
const signal =
  /\b(?:I will|I['’]ll|promise|fault|failure|error|workaround|incident|question|decision|decided|failed)\b|\?/i;
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const digest = (value, replacer) => hash(JSON.stringify(value, replacer));
const plain = value => value != null && Object.getPrototypeOf(value) === Object.prototype;
const canonical = (_, value) =>
  plain(value)
    ? Object.fromEntries(
        Object.keys(value)
          .sort()
          .map(key => [key, value[key]]),
      )
    : value;
const text = value => typeof value === 'string' && Boolean(value);
const requireThat = (allowed, message = 'scope unavailable') => {
  if (!allowed) throw Error(message);
};
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');
const ordered = (...values) =>
  values.every((value, i) => Number.isFinite(value) && (i === 0 || values[i - 1] <= value));
const positive = value => Number.isFinite(value) && value > 0;
const exhausted = window => window?.used_percent === 100;
const may = (task, states) => !task.hold && states.includes(task.state);
const valid = (shape, value) =>
  Object.entries(shape).every(([key, rule]) =>
    typeof rule === 'function' ? rule(value?.[key]) : rule === value?.[key],
  );
const taskShape = { declaration: Boolean, state: state => states.includes(state) };
const questionShape = { opened: Number.isFinite, default: value => value !== undefined };
const windowSeconds = { five_hour: 18000, seven_day: 604800 };
const windowShape = { fresh: true, cycle: text, resets_at: Number.isFinite };
const assigned = (plan, { session, generation }) =>
  text(session) && text(generation) && valid({ session, generation, allocation: text }, plan);
const abandoned = ({ plan, input }) => plan?.kind === 'retire' && !assigned(plan, input ?? {});
const sha256 = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
const oid = value => typeof value === 'string' && /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/.test(value);
const treeMatches = (snapshot, tree, measured = false) =>
  snapshot?.tree === tree && (!measured || sha256(snapshot?.map));
const incident = (task, identity, evidence) => ({
  id: 'incident:' + hash(JSON.stringify([task.id, ...identity])),
  kind: 'incident',
  parent: task.id,
  owner: task.owner,
  state: 'unresolved',
  ...evidence,
});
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
const bookName = key => 'book-' + hash(key) + '.json';
const bookNames = root => new Set(readdirSync(root).filter(name => /^book-.+\.json$/.test(name)));
async function peerBooks(root, owners, own, load, names) {
  const files = new Set(names),
    books = [];
  for (const [key, { tasks }] of owners) {
    const file = bookName(key);
    files.delete(file);
    if (key === own) continue;
    try {
      books.push(...validateBook(await load(join(root, file)), JSON.parse(key), tasks).rows);
    } catch {
      return;
    }
  }
  return files.size ? undefined : books;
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
const approved = (task, decision) =>
  decision?.kind === 'decision' &&
  decision.parent === task.id &&
  text(decision.approver) &&
  decision.state === 'approved' &&
  same(decision.declaration, task.declaration);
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
  writable: ['feedback/issues/ISSUE-NAME', 'cache/scratch/NAME', 'feedback/lead/inbox/NAME.txt'],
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
const boundTask = row => (row.kind === 'task' ? row.id : row.parent);
const settled = row => row?.kind === 'question' && ['answered', 'expired'].includes(row.state);
const recordIdentity = row =>
  text(row?.id) &&
  text(row.kind) &&
  row.id.length <= 120 &&
  row.id.match(reference)?.[0] === row.id &&
  row.id.startsWith(row.kind + ':') &&
  (row.kind !== 'question' || settled(row) === (row.resolution !== undefined));
const protectedFields = ['actions', 'shadow', 'judgments', 'holder', 'approver'];
/** The actor's view of its owner book: its rows, insert-once staging, compare-and-set and checked writes. */
function rowBook({ rows: records, revision, owner }, actor, publish) {
  const owned = row => boundTask(row) === actor.task;
  const rows = new Map(records.filter(owned).map(row => [row.id, row]));
  const stageOnce = (entries, row) => !rows.has(row.id) && entries.push(row);
  const cas = expected => requireThat(expected === revision, 'revision conflict');
  async function save(entries, final) {
    const inserted = entries.filter(row => !rows.has(row.id));
    for (const row of entries) rows.set(row.id, { ...row, revision: revision + 1 });
    records = [
      ...records.map(row => (owned(row) ? rows.get(row.id) : row)),
      ...inserted.map(row => rows.get(row.id)),
    ];
    await publish({ owner, revision: revision + 1, rows: records }, final);
    return ++revision;
  }
  /** Reads one row; an open defect promise reports its current holder. */
  function read(id) {
    const row = rows.get(id);
    if (!valid({ kind: 'promise', type: 'defect', state: 'open' }, row)) return row;
    const holder =
      records.findLast(
        task => task.kind === 'task' && task.declaration.defects?.[actor.task]?.[id] === true,
      ) ?? rows.get(actor.task);
    if (holder.id === actor.task && row.owner && row.owner !== holder.owner) return row;
    const { refused, grants } = holder.shadow ?? {};
    const relinquished =
      (holder.id !== actor.task &&
        (refused || (grants?.length && grants.every(grant => grant.receipt?.kind === 'no-effect')))) ||
      ['closed', 'dropped'].includes(holder.state) ||
      holder.actions?.some(action => action.grant && action.plan?.kind === 'retire' && !abandoned(action));
    return { ...row, owner: relinquished ? actor.lead : holder.owner };
  }
  /** Writes one row of the actor's task under the row rules; a signed review promotes a ready task. */
  function write(expected, row, successor) {
    cas(expected);
    requireThat(recordIdentity(row), 'invalid record identity');
    const prior = rows.get(row.id),
      root = rows.get(actor.task);
    if (row.owner && row.owner !== actor.worker && row.owner === read(row.id)?.owner) row.owner = prior.owner;
    const isTask = row.kind === 'task';
    // A task row: only the lead creates it, its declaration never changes, terminal states need a receipt.
    requireThat(
      isTask
        ? actor.role === 'lead' &&
            row.id === actor.task &&
            row.owner === actor.worker &&
            row.parent === undefined
        : root &&
            (row.parent === undefined || row.parent === actor.task) &&
            (row.owner === undefined || row.owner === actor.worker),
    );
    if (row.kind === 'promise') {
      const { type, state, artifact } = row;
      const changed = key => !same(prior?.[key], row[key]);
      requireThat(type == null || typeof type === 'string' || !changed('type'));
      if ([prior?.type, type].includes('defect') && ['type', 'state', 'artifact'].some(changed)) {
        requireThat(actor.role === 'lead' || (!prior && state === 'open'));
        requireThat(
          state === 'open' ||
            (sha256(artifact) &&
              rows
                .values()
                .some(
                  review =>
                    approved(root, review) && review.defect === row.id && review.artifact === artifact,
                )),
        );
      }
    }
    if (isTask && (!valid(taskShape, row) || (prior && !same(prior.declaration, row.declaration))))
      throw Error('invalid task declaration or state');
    if (
      isTask &&
      row.state !== prior?.state &&
      ['landed', 'closed'].some(state => state === row.state || state === prior?.state)
    )
      throw Error('terminal state requires an action receipt');
    requireThat(!isTask || row.state !== 'reviewed' || prior?.state === 'reviewed');
    requireThat(
      protectedFields.every(key => !Object.hasOwn(row, key) || same(row[key], prior?.[key])) &&
        (!Object.hasOwn(row, 'hold') || same(row.hold, prior?.hold)),
      'protected record field',
    );
    const signed = row.kind === 'decision' && row.state === 'approved';
    const approver = signed ? actor.subject : undefined;
    requireThat(
      signed
        ? ['lead', 'reviewer'].includes(actor.role) &&
            actor.approval === digest([expected, row]) &&
            approved(root, { ...row, approver })
        : actor.role !== 'reviewer' && !prior?.approver,
      'approval requires a bound signer',
    );
    requireThat(!settled(prior) && (!settled(row) || (row.state === 'answered' && actor.role === 'lead')));
    if (row.kind === 'question' && !valid(questionShape, row))
      throw Error('question needs opening time and default');
    if (prior?.kind === 'question')
      requireThat(
        row.opened === prior.opened &&
          same(row.default, prior.default) &&
          (row.deadline === prior.deadline || row.deadline > (prior.deadline ?? prior.opened + 1800000)),
        'question terms are frozen',
      );
    if (row.deadline !== undefined && !Number.isFinite(row.deadline))
      throw Error('deadline must be a finite timestamp');
    if (row.deadline > row.opened + 1800000 && !row.reason?.trim())
      throw Error('extended deadline needs a reason');
    const entry = {
      ...row,
      ...(!isTask && { parent: actor.task }),
      ...Object.fromEntries(protectedFields.map(key => [key, prior?.[key]])),
      approver,
      hold: prior?.holder || actor.role !== 'lead' ? prior?.hold : row.hold,
    };
    if (
      successor !== undefined ||
      (prior?.kind === 'promise' && prior.every !== undefined && row.state === 'closed')
    ) {
      const { every, deadline, state } = prior ?? {},
        now = actor.now;
      const next = {
        ...prior,
        id: successor,
        deadline: deadline + every * Math.max(1, 1 + Math.floor((now - deadline) / every)),
      };
      requireThat(
        state === 'open' &&
          row.kind === 'promise' &&
          row.state === 'closed' &&
          integer(every) &&
          every > 0 &&
          ordered(now, next.deadline) &&
          now < next.deadline &&
          recordIdentity(next) &&
          !rows.has(successor),
        'invalid recurrence',
      );
      return save([entry, next]);
    }
    return save(
      signed && row.result && root.state === 'ready' ? [entry, { ...root, state: 'reviewed' }] : [entry],
    );
  }
  return { rows, records, stageOnce, save, read, write, cas };
}
const scopeOf = ({ project, lead, task }) => [project, lead, task];
const nativeValue = (proof, { key, grant, digest }) =>
  same(proof?.key, key) && same(proof.grant, grant) && proof.digest === digest ? proof.value : undefined;
const receive = async (receipt, binding) =>
  nativeValue(structuredClone(typeof receipt?.then === 'function' ? await receipt : receipt), binding);
const fileIdentity = ({ dev, ino }) => [dev, ino];
const regular = stat => stat.isFile() && stat.nlink === 1;
function directory(path, identity) {
  const stat = lstatSync(path);
  requireThat(
    stat.isDirectory() && realpathSync(path) === path && same(identity, fileIdentity(stat)),
    'registered directory unavailable',
  );
}
function withFile(path, flags, run) {
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | flags);
  try {
    return run(fd);
  } finally {
    closeSync(fd);
  }
}
const read = (path, expectedHash) =>
  withFile(path, constants.O_NONBLOCK, fd => {
    requireThat(regular(fstatSync(fd)), 'unverified file');
    const bytes = readFileSync(fd);
    requireThat(hash(bytes) === expectedHash, 'bootstrap digest changed');
    return JSON.parse(bytes);
  });
const writeStage = promisify(writeFile),
  readBook = promisify(readFile);
const syncFd = fd =>
  new Promise((resolve, reject) => fsync(fd, error => (error ? reject(error) : resolve())));

const inode = path => {
  const stat = lstatSync(path, { throwIfNoEntry: false });
  return stat && fileIdentity(stat);
};
async function replace(rootFd, path, value, cut, commit) {
  const target = join('/proc/self/fd', String(rootFd), basename(path));
  const temporary = target + '.' + randomUUID() + '.tmp';
  const fd = openSync(
    temporary,
    constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW,
    0o600,
  );
  let installed = false;
  try {
    await writeStage(fd, JSON.stringify(value));
    cut?.(path, 'write');
    await syncFd(fd);
    cut?.(path, 'file-sync');
    const identity = fileIdentity(fstatSync(fd));
    await commit(() => {
      renameSync(temporary, target);
      installed = true;
      return { fd, identity };
    });
  } finally {
    if (!installed) {
      closeSync(fd);
      rmSync(temporary, { force: true });
    }
  }
  cut?.(path, 'rename');
  try {
    await syncFd(rootFd);
  } catch (error) {
    return error;
  }
  cut?.(path, 'directory-sync');
}
const fields = (value, schema) =>
  plain(value) && Object.keys(value).every(key => Object.hasOwn(schema, key)) && valid(schema, value);
const integer = value => Number.isSafeInteger(value) && value >= 0;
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
const pace = {
  baseline: value => ordered(0, value, 100),
  gross: value => value === undefined || ordered(0, value),
  edges: value =>
    Array.isArray(value) &&
    value.every(Number.isFinite) &&
    (value.length === 2 ||
      (value.length === 5 &&
        positive(value[2]) &&
        value[0] <= value[1] &&
        value[3] <= 0 &&
        value[4] >= 0 &&
        value.slice(0, 2).every(Number.isSafeInteger))),
  until: integer,
  cycle: text,
};
const accountPolicy = {
  windows: value =>
    plain(value) &&
    Object.entries(value).every(([name, row]) => Object.hasOwn(windowSeconds, name) && fields(row, pace)),
};
const configSchema = {
  slots: value => integer(value) && value > 0,
  stallSeconds: integer,
  accounts: value =>
    plain(value) &&
    Object.entries(value).every(([id, row]) => /^[\w-]+:[\w-]+$/.test(id) && fields(row, accountPolicy)),
};
function bootstrap(root, cut, roster) {
  requireThat(sha256(cut) && sha256(roster), 'unbound bootstrap');
  const value = read(join(root, 'bootstrap-' + cut), cut);
  requireThat(
    fields(value, {
      roster,
      policy: value => fields(value, configSchema),
      judge: value => fields(value, { model: sha256, policy: sha256 }),
    }),
    'invalid bootstrap policy',
  );
  return value;
}
function validateBook(book, owner, tasks) {
  const rows = book?.rows;
  requireThat(
    plain(book) &&
      same(book.owner, owner) &&
      integer(book.revision) &&
      Array.isArray(rows) &&
      rows.every(row => recordIdentity(row) && integer(row.revision) && row.revision <= book.revision),
    'invalid owner book',
  );
  const roots = new Map(rows.filter(row => row.kind === 'task').map(row => [row.id, row]));
  requireThat(
    [...roots.values()].every(row => row.parent === undefined && valid(taskShape, row)),
    'invalid task root',
  );
  requireThat(
    new Set(rows.map(row => JSON.stringify([boundTask(row), row.id]))).size === rows.length &&
      rows.every(
        row =>
          roots.has(boundTask(row)) && roots.get(boundTask(row)).owner === tasks.get(boundTask(row))?.worker,
      ),
    'ambiguous owner book',
  );
  return book;
}
const judgeBinding = ({ project, lead, task, turn, cut }, reply, issuer, judge) => ({
  project,
  lead,
  task,
  turn,
  reply,
  issuer,
  config: cut,
  ...judge,
});
const checkedEvidence = (proof, binding, replyHash) =>
  valid(binding, proof) &&
  proof.digest === replyHash &&
  Array.isArray(proof.records) &&
  proof.records.every(
    row => Array.isArray(row) && row.length === 3 && text(row[0]) && integer(row[1]) && sha256(row[2]),
  ) &&
  Array.isArray(proof.receipts) &&
  proof.receipts.every(sha256);
function importBook(legacy, owner, registration, judgeAt) {
  requireThat(
    integer(legacy?.revision) && Array.isArray(legacy.rows) && legacy.rows.every(recordIdentity),
    'invalid legacy revision',
  );
  let held = false;
  const rows = legacy.rows.map(row => {
    const binding = registration.binding(row),
      { task, approver } = binding ?? {};
    requireThat(
      same([binding?.project, binding?.lead], owner) &&
        registration.tasks.has(task) &&
        (row.kind === 'task'
          ? row.id === task && row.parent === undefined
          : row.parent === undefined || row.parent === task),
      'unverified legacy owner',
    );
    requireThat(
      row.kind !== 'decision' ||
        row.state !== 'approved' ||
        (text(approver) && (row.approver === undefined || row.approver === approver)),
      'unverified legacy approval',
    );
    const actions = row.actions?.map(action => {
      const grant = binding.action?.(action);
      requireThat(
        grant == null ||
          (Array.isArray(grant) &&
            grant.length === 6 &&
            grant[5] != null &&
            grant[1] === registration.tasks.get(task).worker &&
            grant[2] === action.input?.kind &&
            [grant[0], grant[3], grant[4]].every(text) &&
            action.digest === digest(action.input)),
        'unverified legacy grant',
      );
      return { ...action, grant: grant ?? null };
    });
    const pins = new Map(),
      judgments = row.judgments?.map(entry => {
        const { proof, reply, digest: replyHash } = entry,
          grant = binding.judgment?.(entry);
        const [project, lead] = owner,
          { config, turn, reply: replyId } = proof ?? {};
        requireThat(
          row.kind === 'task' &&
            text(row.owner) &&
            text(grant) &&
            (entry.grant === undefined || entry.grant === grant) &&
            entry.claim === undefined &&
            entry.outcome === undefined &&
            [turn, replyId].every(text) &&
            same(entry.key, [project, lead, task, 'judge', turn, replyId]) &&
            typeof reply === 'string' &&
            digest(reply) === replyHash &&
            checkedEvidence(
              proof,
              judgeBinding({ project, lead, task, turn, cut: config }, replyId, row.owner, judgeAt(config)),
              replyHash,
            ),
          'unverified legacy judgment',
        );
        held ||= (pins.get(turn) ?? config) !== config;
        pins.set(turn, config);
        return { ...entry, grant };
      });
    return {
      ...row,
      ...(row.kind !== 'task' && { parent: task }),
      ...(approver && row.kind === 'decision' && { approver }),
      ...(actions && { actions }),
      ...(judgments && { judgments }),
    };
  });
  return { book: validateBook({ owner, revision: legacy.revision, rows }, owner, registration.tasks), held };
}
const headChanged = Symbol();
const roles = new Map(
  Object.entries({
    lead: 'read write check expire act release',
    worker: 'read write act',
    reviewer: 'write',
    hook: 'expire stop',
    scheduler: 'check expire',
    replay: 'act judge',
    operator: 'hold release',
  }).map(([role, verbs]) => [role, verbs.split(' ')]),
);
function enrolled(entries) {
  const owners = new Map(
    [...entries].map(([key, entry]) => {
      const { binding, offlineImport, ...data } = entry;
      return [key, { ...entry, ...structuredClone(data) }];
    }),
  );
  const projects = new Map();
  for (const [key, { aliases, cwd, cut, roster }] of owners) {
    const owner = JSON.parse(key);
    requireThat(
      Array.isArray(owner) &&
        owner.length === 2 &&
        owner.every(text) &&
        aliases.has(cwd) &&
        sha256(cut) &&
        sha256(roster),
      'invalid owner registration',
    );
    for (const alias of aliases.values()) {
      const directoryKey = JSON.stringify(alias),
        [project] = owner;
      requireThat(
        !projects.has(directoryKey) || projects.get(directoryKey) === project,
        'ambiguous project registration',
      );
      projects.set(directoryKey, project);
    }
  }
  return owners;
}
/** Returns helm's verbs over one engine for one host and credential; each verb is one bounded transaction. */
export function helm(host, credential) {
  const { root } = host,
    [identity, lock] = structuredClone([host.identity, host.lock]);
  const lockPath = join(root, 'helm.lock');
  const disk = host.disk,
    { root: diskRoot, source } = disk ?? {};
  enrolled(host.owners);
  const pinned = () => {
    directory(root, identity);
    withFile(lockPath, constants.O_NONBLOCK, fd => {
      const stat = fstatSync(fd);
      requireThat(regular(stat) && same(lock, fileIdentity(stat)), 'host lock replaced');
    });
  };
  // Runs one verb inside its deadline and traces lateness; `check` maps retry symbols to hold reasons.
  const enter = async (verb, run) => {
    const start = performance.now();
    const deadline = Math.min(
      start + budgets[verb],
      host.deadline?.() ?? Infinity,
      verb === 'check' ? (host.checkDeadline?.() ?? Infinity) : Infinity,
    );
    const abort = new AbortController(),
      { signal } = abort,
      trace = {};
    const context = {
      deadline,
      signal,
      trace,
      timely() {
        if (signal.aborted || performance.now() >= deadline) throw expired;
      },
    };
    let timer;
    const timeout = new Promise(resolve => {
      timer = setTimeout(
        () => {
          if (!context.committed) {
            abort.abort();
            resolve(expired);
          }
        },
        Math.floor(deadline - performance.now()) - 1,
      );
    });
    let result = await Promise.race([run(context), timeout])
      .catch(error => {
        if (retries.includes(error) || error === headChanged) return error;
        if (verb === 'check' && error.message === conflict) return busy;
        throw error;
      })
      .finally(() => clearTimeout(timer));
    const elapsed = performance.now() - start,
      late = elapsed >= deadline - start;
    if (late && !context.committed) result = expired;
    if (retries.includes(result)) trace.disposition = result.description;
    if (late || Object.keys(trace).length) {
      try {
        host.trace?.(verb, { ...trace, late, elapsed });
      } catch {}
    }
    if (verb === 'check') {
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
    }
    if (!trace.disposition) return result;
    if (verb === 'judge') return unavailable;
    if (verb !== 'act') throw Error(result.description + '; retry');
  };
  const retry = async ({ timely }, run, allowed = () => true) => {
    for (;;) {
      try {
        return await run();
      } catch (error) {
        timely();
        if ((error !== busy && error.message !== conflict) || !allowed()) throw error;
        await new Promise(resolve => setImmediate(resolve));
      }
    }
  };
  // One book transaction: authenticate, pin root and book, run the verb, publish under the lock and fence.
  const edit = async (verb, input, run, context) => {
    const { signal, timely, trace } = context;
    timely();
    const snapshot = structuredClone(input),
      version = host.version?.(),
      pins = new Map();
    if (!text(version) && !integer(version)) throw unknownHost;
    const authenticate = () => host.authenticate(credential, signal);
    const actor = structuredClone(await authenticate());
    timely();
    requireThat(roles.get(actor?.role)?.includes(verb) && text(actor.subject));
    const checking = verb === 'check',
      authority = host.reservations;
    const current = () => authority === host.reservations && authority.current();
    let head;
    if (checking) {
      const [id, request] = snapshot;
      requireThat(
        id === actor.task &&
          actor.observation === digest(request ?? null) &&
          (!request || actor.role === 'lead'),
      );
      if (!(authority?.root === root && same([authority.identity, authority.lock], [identity, lock])))
        throw headChanged;
      const { owners, ...decision } = current() ?? {};
      if (!(owners instanceof Map)) throw headChanged;
      head = { owners: enrolled(owners), decision: structuredClone(decision), names: bookNames(root) };
    }
    const registrations = head?.owners ?? enrolled(host.owners);
    const owner = scopeOf(actor).slice(0, 2),
      ownerKey = JSON.stringify(owner);
    const registration = registrations.get(ownerKey),
      task = registration?.tasks.get(actor.task);
    requireThat(
      scopeOf(actor).every(text) &&
        text(task?.worker) &&
        actor.worker === task.worker &&
        (actor.role !== 'lead' || actor.subject === actor.lead) &&
        (!['worker', 'hook'].includes(actor.role) || actor.subject === actor.worker),
    );
    const cwd = actor.cwd ?? registration.cwd;
    requireThat(registration.aliases.has(cwd));
    directory(cwd, registration.aliases.get(cwd));
    pinned();
    const { cut, roster, history } = registration,
      active = !checking && bootstrap(root, cut, roster);
    const rosterAt = config => (config === cut ? roster : history?.get(config));
    const judgeAt = config =>
      config === cut ? active.judge : bootstrap(root, config, rosterAt(config)).judge;
    const path = join(root, bookName(ownerKey));
    const rootFd = openSync(root, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_DIRECTORY);
    let committed = false,
      durable,
      gate;
    const verify = (until = Infinity) => {
      requireThat(same(inode(root), identity) && same(inode(lockPath), lock), 'root or lock changed');
      requireThat(version === host.version(), conflict);
      if (head) {
        const { owners, ...decision } = current() ?? {};
        if (!same(head, { owners, decision, names: bookNames(root) })) throw headChanged;
      }
      for (const [file, pin] of pins) {
        if (performance.now() >= until) throw expired;
        requireThat(same(inode(file), pin?.identity), conflict);
      }
    };
    const live = async () => {
      requireThat(same(actor, await authenticate()));
      timely();
    };
    const load = async file => {
      pins.set(file, undefined);
      const fd = openSync(file, constants.O_NOFOLLOW | constants.O_NONBLOCK);
      const stat = fstatSync(fd);
      pins.set(file, { fd, identity: fileIdentity(stat) });
      requireThat(regular(stat), 'unverified file');
      return JSON.parse(await readBook(fd));
    };
    const boundary = async run => {
      await live();
      return locked(
        lockPath,
        lock,
        until => {
          verify(until);
          const reason = gate?.();
          timely();
          if (performance.now() >= until) throw expired;
          if (reason) throw reason;
          run?.();
        },
        signal,
      );
    };
    const publish = async (next, final = verb !== 'act' && verb !== 'judge') => {
      await host.beforeWrite?.(signal);
      timely();
      const prior = pins.get(path);
      const error = await replace(rootFd, path, next, host.cut, rename =>
        boundary(() => {
          pins.set(path, rename());
          committed = true;
          if (final) context.committed = true;
        }),
      ).finally(() => {
        if (prior && pins.get(path) !== prior) closeSync(prior.fd);
      });
      durable = !error;
      if (error) trace.syncError = error.message;
    };
    try {
      requireThat(same(identity, fileIdentity(fstatSync(rootFd))), 'registered directory unavailable');
      let book,
        importHeld = false;
      try {
        book = validateBook(await load(path), owner, registration.tasks);
      } catch (error) {
        if (error.code !== 'ENOENT' || !registration.offlineImport) throw error;
        requireThat(
          (actor.role === 'lead' && verb === 'read') || (verb === 'stop' && actor.enrollment === 'shadow'),
        );
        ({ book, held: importHeld } = importBook(
          await registration.offlineImport(),
          owner,
          registration,
          judgeAt,
        ));
        requireThat(
          importHeld === (verb === 'stop'),
          importHeld ? 'legacy book held: judge binding changed' : undefined,
        );
        if (!importHeld) await publish(book);
      }
      const result = await run(snapshot, rowBook(book, actor, publish), actor, live, {
        registration,
        head,
        cwd,
        rosterAt,
        judgeAt,
        importHeld,
        signal,
        authority,
        condition: Object.freeze({ version, deadline: context.deadline }),
        renew: async settle => {
          const result = await retry(context, () => edit(verb, snapshot, settle, context));
          committed = true;
          return result;
        },
        trace,
        peers: () => peerBooks(root, registrations, ownerKey, load, head.names),
        fence: (check, idle) => {
          gate = check;
          if (idle) return boundary();
        },
        barrier: async () => {
          if (durable === false) throw unknownHost;
          try {
            if (!durable) await syncFd(rootFd);
          } catch (error) {
            trace.syncError = error.message;
            throw unknownHost;
          }
          durable = true;
          await live();
          verify();
        },
      });
      if (!committed) {
        await live();
        verify();
        timely();
      }
      return result;
    } finally {
      for (const pin of pins.values()) if (pin) closeSync(pin.fd);
      closeSync(rootFd);
    }
  };
  const transaction = (verb, input, run) => enter(verb, context => edit(verb, input, run, context));
  return {
    read: id => transaction('read', id, (id, book) => book.read(id)),
    write: (expected, row, successor) =>
      transaction('write', [expected, row, successor], (input, book) => book.write(...input)),
    /** Holds the actor's task with a reason. */
    hold: (expected, reason) =>
      transaction('hold', [expected, reason], ([expected, reason], { rows, save, cas }, actor) => {
        cas(expected);
        const task = rows.get(actor.task);
        requireThat(task && text(reason) && (!task.holder || task.holder === actor.subject));
        return save([{ ...task, hold: reason, holder: actor.subject }]);
      }),
    /** Releases a hold; an operator hold needs its holder. */
    release: expected =>
      transaction('release', expected, (expected, { rows, save, cas }, actor) => {
        cas(expected);
        const task = rows.get(actor.task);
        requireThat(
          task?.hold &&
            (task.holder
              ? task.holder === actor.subject && actor.role === 'operator'
              : actor.role === 'lead'),
        );
        return save([{ ...task, hold: undefined, holder: undefined }]);
      }),
    /** Admits, observes or replays a launch for task `id`; a fresh grant carries its tier's level. */
    check: (id, request) =>
      enter('check', context => {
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
                    await host.observe(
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
      }),
    /** Expires an open question at its deadline to its default. */
    expire: (id, now) =>
      transaction('expire', [id, now], ([id, now], { rows, save }, actor) => {
        requireThat(id === actor.action && Number.isFinite(now) && now === actor.now);
        const row = rows.get(id);
        if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
          return save([{ ...row, state: 'expired', resolution: row.default }]);
      }),
    /** Captures one Stop reply into incidents and HOLD, bound to the checked turn. */
    stop: (id, replyId, reply) =>
      enter('stop', context => {
        let checked;
        const capture = async (
          [id, replyId, reply],
          { rows, save, stageOnce },
          actor,
          live,
          { registration, rosterAt, judgeAt, importHeld },
        ) => {
          const task = rows.get(id),
            { grant, protocol } = actor,
            replyHash = typeof reply === 'string' && digest(reply);
          requireThat(
            id === actor.task &&
              task &&
              text(replyId) &&
              replyHash &&
              text(actor.turn) &&
              protocol === 'v1' &&
              protocol === registration.tasks.get(id).protocol &&
              same(actor.reply, [replyId, replyHash]),
            'unbound shadow reply',
          );
          const shadow = actor.enrollment === 'shadow',
            turnKey = [...scopeOf(actor), 'judge', actor.turn],
            key = [...turnKey, replyId];
          const turnEntries = task.judgments?.filter(item => same(item.key.slice(0, 5), turnKey)) ?? [];
          requireThat(
            shadow ||
              (!checked && actor.enrollment === 'legacy' && actor.cut === undefined && !turnEntries.length),
            'unbound shadow reply',
          );
          let proof;
          if (shadow) {
            requireThat(sha256(actor.roster) && actor.roster === rosterAt(actor.cut), 'unbound bootstrap');
            const judge = judgeAt(actor.cut),
              binding = judgeBinding(actor, replyId, actor.subject, judge);
            requireThat(text(grant), 'unbound shadow reply');
            proof = structuredClone(await host.checkedReply?.(structuredClone(actor)));
            await live();
            requireThat(checkedEvidence(proof, binding, replyHash), 'unbound shadow reply');
            const request = [actor, proof];
            requireThat(same((checked ??= request), request), 'Stop binding changed');
            const previous = turnEntries.find(item => same(item.key, key));
            requireThat(
              importHeld
                ? previous
                : turnEntries.every(item => valid(judge, item.proof) && item.proof.config === actor.cut),
              'judge binding changed',
            );
            if (previous) {
              requireThat(previous.grant === grant);
              requireThat(previous.digest === replyHash, 'reply changed');
              requireThat(same(previous.proof, proof), 'evidence changed');
              return {
                ...previous.result,
                hold: importHeld ? previous.result.hold || 'HOLD' : previous.result.hold,
                correction: null,
              };
            }
          }
          let hold = task.hold;
          const resolved = new Set(),
            entries = [];
          for (const { 0: sentence, index } of reply.matchAll(
            /[^;\r\n]+?(?:[.!?](?=["'”’\x60)\]]*(?:\s|$))|(?=[;\r\n]|$))/g,
          )) {
            const refs = sentence.match(reference) ?? [];
            const held = operatorHold.test(sentence);
            if (!refs.length && !held && !signal.test(sentence)) continue;
            const known = refs.filter(ref => rows.has(ref));
            for (const ref of known) resolved.add(ref);
            const state = known.length && known.length === refs.length ? 'resolved' : 'unresolved';
            if (
              stageOnce(
                entries,
                incident(task, proof ? [...key, index] : [replyId, index], { state, index, span: reply }),
              ) &&
              held
            )
              hold ||= 'HOLD';
          }
          const unresolved = entries.some(entry => entry.state === 'unresolved');
          const result = {
            resolved: [...resolved],
            hold,
            correction: unresolved ? 'Record a disposition for captured candidates.' : null,
          };
          if (proof)
            entries.push({
              ...task,
              hold,
              judgments: [...(task.judgments ?? []), { key, grant, digest: replyHash, proof, reply, result }],
            });
          else if (hold !== task.hold) entries.push({ ...task, hold });
          if (entries.length) await save(entries);
          return result;
        };
        return retry(
          context,
          () => edit('stop', [id, replyId, reply], capture, context),
          () => checked,
        );
      }),
    /** Claims, runs and settles the pinned shadow judge for one reply. */
    judge: (id, replyId) =>
      enter('judge', async context => {
        let release;
        const step = (finish, reader) =>
          edit(
            'judge',
            [id, replyId],
            async ([id, replyId], { rows, save }, actor, live, { rosterAt, judgeAt, barrier, condition }) => {
              requireThat(
                id === actor.task &&
                  actor.operation === 'judge' &&
                  actor.issuer === actor.worker &&
                  text(actor.grant) &&
                  sha256(actor.roster) &&
                  actor.roster === rosterAt(actor.cut),
              );
              const task = rows.get(id),
                key = [...scopeOf(actor), 'judge', actor.turn, replyId];
              const intent = task?.judgments?.find(item => same(item.key, key));
              requireThat(
                intent?.grant === actor.grant &&
                  same(actor.reply, [replyId, intent.digest]) &&
                  checkedEvidence(
                    intent.proof,
                    judgeBinding(actor, replyId, actor.issuer, judgeAt(actor.cut)),
                    intent.digest,
                  ),
              );
              const { reply, proof, grant, claim, outcome } = intent,
                binding = { key, digest: digest([key, reply, proof, grant], canonical), grant };
              requireThat(
                (claim === undefined || claim === binding.digest) &&
                  (!finish || (claim === finish.claim && same(actor, reader))),
              );
              if (outcome || (!finish && !(release = await locked(root, identity)))) return { outcome };
              const entry = { ...intent, claim: binding.digest, ...finish };
              if (finish || !claim)
                await save(
                  [{ ...task, judgments: task.judgments.map(item => (item === intent ? entry : item)) }],
                  Boolean(finish),
                );
              if (finish) return finish;
              await barrier();
              return { binding, reply, proof, actor, live, condition };
            },
            context,
          );
        try {
          const { binding, reply, proof, actor, live, condition, outcome } = await step();
          if (!binding) return outcome;
          const { config, model, policy } = proof,
            { timely, signal } = context;
          const bridge = host.native(structuredClone(actor));
          let value;
          try {
            timely();
            value = await receive(bridge.lookup(structuredClone(binding), signal), binding);
            if (value === null && (await host.permits(binding.grant, [...binding.key], binding.digest))) {
              await live();
              value = await receive(
                bridge.submitOnce(
                  structuredClone(binding),
                  structuredClone({ reply, proof }),
                  condition,
                  signal,
                ),
                binding,
              );
            }
          } catch {}
          timely();
          if (!fields(value, { config, model, policy, complete: value => typeof value === 'boolean' }))
            return unavailable;
          return (await retry(context, () => step({ outcome: value, claim: binding.digest }, actor))).outcome;
        } finally {
          release?.();
        }
      }),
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
          const adapter = host.native(actor);
          const call = async (method, step, ...args) => {
            await live();
            const binding = { key: [...key, ...step], digest: inputHash, grant };
            return receive(adapter[method](structuredClone(binding), ...args, signal), binding);
          };
          const permit = async () =>
            requireThat(await host.permits(structuredClone(grant), [...key], inputHash));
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
