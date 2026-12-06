import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import {
  closeSync, constants, fstatSync, fsyncSync, lstatSync, openSync, readdirSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync,
} from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual as same } from 'node:util';
const closedWindow = Symbol('unknown-window'), diskOverrun = Symbol('disk.cap');
async function bounded(deadline, run, timeout) {
  const abort = new AbortController();
  let timer;
  const elapsed = new Promise(resolve => {
    timer = setTimeout(() => { abort.abort(); resolve(timeout); }, Math.ceil(deadline - performance.now()));
  });
  try { return await Promise.race([run(abort.signal, elapsed), elapsed]); }
  finally { clearTimeout(timer); }
}
async function locked(path, identity, run, signal) {
  if (signal?.aborted) throw closedWindow;
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  const worker = run === undefined, immediate = worker || signal;
  let status;
  try {
    const stat = fstatSync(fd);
    requireThat((worker ? stat.isDirectory() : regular(stat)) && same(identity, fileIdentity(stat)), 'host lock replaced');
    const child = spawn('flock', ['-x', ...(immediate ? ['-n', '-E', '75'] : ['-w', '10']), '3'], { signal, stdio: ['ignore', 'ignore', 'ignore', fd] });
    [status] = await once(child, 'exit').catch(error => { throw signal?.aborted ? closedWindow : error; });
    if (signal?.aborted) throw closedWindow;
    if (status === 0) return worker ? () => closeSync(fd) : await run();
    requireThat(immediate && status === 75, 'host lock unavailable');
    if (signal) throw closedWindow;
  } finally {
    if (!worker || status !== 0) closeSync(fd);
  }
}
const reference = /\b(task|promise|question|decision|incident):[\w-]+(?:\.[\w-]+)*/g;
const operatorHold = /(?<![\p{L}\p{M}\p{N}])HOLD(?![\p{L}\p{M}\p{N}])/iu;
const signal = /\b(?:I will|I['’]ll|promise|fault|failure|error|workaround|incident|question|decision|decided|failed)\b|\?/i;
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const digest = (value, replacer) => hash(JSON.stringify(value, replacer));
const plain = value => value != null && Object.getPrototypeOf(value) === Object.prototype;
const canonical = (_, value) => plain(value) ? Object.fromEntries(Object.keys(value).sort().map(key => [key, value[key]])) : value;
const text = value => typeof value === 'string' && Boolean(value);
const requireThat = (allowed, message = 'scope unavailable') => { if (!allowed) throw Error(message); };
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');
const ordered = (...values) => values.every((value, i) => Number.isFinite(value) && (i === 0 || values[i - 1] <= value));
const positive = value => Number.isFinite(value) && value > 0;
const exhausted = window => window?.used_percent === 100;
const may = (task, states) => !task.hold && states.includes(task.state);
const owns = (id, owner, record) => record?.task === id && record.owner === owner;
const valid = (shape, value) => Object.entries(shape).every(([key, rule]) =>
  typeof rule === 'function' ? rule(value?.[key]) : rule === value?.[key]);
const taskShape = { declaration: Boolean, state: state => states.includes(state) };
const questionShape = { opened: Number.isFinite, default: value => value !== undefined };
const windowShape = { fresh: true, cycle: text,
  cycle_started_at: Number.isFinite, resets_at: Number.isFinite };
const preservationShape = { stop: 'confirmed', reachable: true, work: work => ['clean', 'saved'].includes(work), resources: Array.isArray };
const sha256 = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
const oid = value => typeof value === 'string' && /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/.test(value);
const treeMatches = (snapshot, tree, measured = false) => snapshot?.tree === tree && (!measured || sha256(snapshot?.map));
const incident = (task, identity, evidence) => ({
  id: 'incident:' + hash(JSON.stringify([task.id, ...identity])), kind: 'incident', parent: task.id, owner: task.owner, state: 'unresolved', ...evidence,
});
function meter({ usage, now }, account, name) {
  const window = usage?.result?.accounts?.find?.(row => row.account_id === account)?.meter?.windows?.[name];
  if (valid(windowShape, window) && window.current === true && ordered(window.observed_at, now) &&
      window.cycle_started_at <= window.observed_at && ordered(0, window.used_percent, 100)) return window;
}
const openRun = list => list.at(-1)?.end === undefined ? list.at(-1) : undefined;
const mark = (history, n, event = history[n - history[0]?.seq]) => event && [event.seq, event.session_id, event.at];
const recoverable = value => plain(value) && same(value, JSON.parse(JSON.stringify(value)));
function incarnations(history, latest, observed) {
  const runs = new Map([...latest.keys()].map(id => [id, []])), last = new Map();
  for (const { session_id: id, provider, kind, at, seq, detail, source } of history) {
    const list = runs.get(id), open = list && openRun(list), window = [detail?.start, detail?.start_latest];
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
    if (open) open.idle = ['session_started', 'session_ended', 'turn_started', 'compacted'].includes(kind) ? undefined :
      ['idle', 'turn_completed'].includes(kind) ? open.idle ?? at : open.idle;
    if (kind === 'session_started' && !['compact', 'clear'].includes(detail?.source)) {
      if (!['startup', 'resume'].includes(detail?.source) || open?.hook !== undefined) return;
      if (open) open.hook = at; else list.push({ hook: at, seq });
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
          const grant = owned[k], key = grant.binding ? grant : grant.row;
          total.set(key, (total.get(key) ?? 0) + to - from);
        }
        from = Math.max(from, to);
      }
    }
  }
  return total;
}
const bookGrants = rows => rows.flatMap(row =>
  (row.shadow?.grants ?? Object.entries(row.shadow?.owned ?? {}).map(([id, { account, at, after }]) =>
    ({ id, account, at, cut: { cursor: after } }))).map(grant => ({ ...grant, row })));
function clock(bindings, task, previous, { state, events, now }) {
  const { snapshot, sessions } = state?.result ?? {};
  const { cursor, events: history, cut } = events?.result ?? {};
  const observed = snapshot?.observed_at, dropped = cut?.dropped, first = +cut?.oldest?.seq || 1;
  if (snapshot?.fresh !== true || snapshot.current !== true || !ordered(observed, now) || now < previous.at || !valid({ gap: false, more: false }, events?.result) ||
      !Array.isArray(history) || (history.at(-1)?.seq ?? 0) !== cursor || !Array.isArray(sessions) || (dropped !== null && dropped?.through_seq !== first - 1) ||
      history.some((event, index) => event.seq !== index + first)) return;
  const grants = bindings.filter(grant => !grant.receipt);
  for (const { row, cut } of grants) if (!row.shadow.grants) cut.event = mark(history, cut.cursor);
  const gaps = cut?.open_gaps;
  if (!Array.isArray(gaps) || [...gaps, ...history.filter(event => event.kind === 'run_gap').map(event => event.detail)].some(gap => gap?.covered_by == null &&
      grants.some(grant => (gap?.account_id ?? grant.account) === grant.account && (gap?.session_id ?? grant.id) === grant.id &&
        !ordered(gap?.to, grant.at)))) return;
  const latest = new Map(grants.sort((a, b) => a.cut.cursor - b.cut.cursor || a.at - b.at).map(grant => [grant.id, grant]));
  const roster = new Map();
  for (const session of sessions) {
    if (!text(session?.id) || roster.has(session.id)) return;
    roster.set(session.id, session);
  }
  const runs = incarnations(history, latest, observed);
  if (!runs || !grants.every(({ cut }) => ordered(first - 1, cut?.cursor, cursor) && same(cut.event, mark(history, cut.cursor))) ||
      ![...runs].every(([id, list]) => {
        const open = openRun(list), session = roster.get(id);
        return open ? session?.availability === 'running' && session.account_id === latest.get(id).account &&
          (Number.isFinite(open.hook) && session.active_since === open.hook || ordered(open.window?.[0], session.active_since, open.window?.[1])) :
          !session || session.availability === 'stopped';
      })) return;
  const legacy = previous.owned && Object.values(previous.owned);
  if (legacy && ((spend(grants, runs, previous.at, true).get(task) ?? 0) < (previous.completed ?? 0) ||
      (spend(grants, runs, previous.at).get(task) ?? 0) < task.declaration.size - Math.min(...legacy.map(claim => claim.remaining)))) return;
  return { runs, latest, roster, amounts: spend(grants, runs, now) };
}
const bookName = key => 'book-' + hash(key) + '.json';
function peerBooks(root, owners, own) {
  const files = new Set(readdirSync(root).filter(name => /^book-.+\.json$/.test(name))), books = [];
  for (const [key, { tasks }] of owners) {
    const file = bookName(key);
    files.delete(file);
    if (key === own) continue;
    try { books.push(...validateBook(read(join(root, file)), JSON.parse(key), tasks).rows); } catch { return; }
  }
  return files.size ? undefined : books;
}
const checksPassed = (gate, sha, checks) => Boolean(sha && gate?.sha === sha &&
  valid({ passed: Array.isArray }, gate) && Array.isArray(checks) && checks.length && checks.every(check => gate.passed.includes(check)));
const approved = (task, decision) => decision?.kind === 'decision' && decision.parent === task.id && text(decision.approver) &&
  decision.state === 'approved' && same(decision.declaration, task.declaration);
const planUnavailable = Symbol('plan-evidence');
function planMatches(plan, actor, brief, scope) {
  if (plan === null) return true;
  const { seal, rulings, head } = plan ?? {};
  if (!text(head?.writer) || !sha256(head.position) || !text(brief) ||
      !Array.isArray(seal) || seal[0] !== 'plan' || !sha256(seal[4]) || !Array.isArray(rulings)) return false;
  const positions = Array.from(rulings, ruling => ruling?.[1] === actor.lead && ruling[0]);
  const verdict = positions.length ? ['CHANGES', positions.map((_, i) => [seal[4], i])] : ['APPROVE'];
  return positions.every(sha256) && new Set(positions).size === positions.length &&
    same(seal.slice(5), verdict) &&
    scope === digest([scopeOf(actor), hash(brief), seal, positions]);
}
function admission(task, rows, { now, pricedAt = now, request: { account, scope, brief }, actor, source, policy, queueEligible }, head,
  occupied, remaining, windows, session) {
  const { declaration } = task;
  if (!may(task, ['declared', 'running'])) return 'held';
  if (!approved(task, rows.get(source?.approval)) || !declaration.scope || !same(scope, declaration.scope)) return 'scope';
  if (declaration.tree !== undefined && (!declaration.target || source?.target !== declaration.target ||
      source.hull?.verdict !== 'pass' || !treeMatches(source.hull.candidate, declaration.tree) ||
      !treeMatches(source.hull.base, source.target) || !checksPassed(source.gate, declaration.sha, declaration.checks))) return 'evidence';
  if (!planMatches(source?.plan, actor, brief, scope)) return planUnavailable.description;
  const { operator, revert, coverage, queued } = head;
  if (occupied >= policy.slots || remaining <= 0 || session && session.availability !== 'stopped' ||
      occupied >= 6 && (revert?.at >= operator || queued && queueEligible !== true || occupied > 6 && coverage === 'lost'))
    return 'reservation';
  const pacing = policy.accounts?.[account]?.windows;
  const { id: review, rate } = declaration.rateReview ?? {}, usage = [...windows.values()];
  if (!usage.length || !review || !positive(rate) || !ordered(pricedAt, now)) return 'unknown-policy';
  if (usage.includes(undefined)) return 'unknown-window';
  if (usage.some(exhausted)) return 'exhausted';
  let underuse = false;
  for (const [name, window] of windows) {
    const pace = pacing?.[name];
    if (!pace || pace.cycle !== window.cycle || !ordered(0, pace.baseline, window.used_percent)) return 'unknown-policy';
    const horizon = pace.until - now;
    if (horizon <= 0) return 'unknown-policy';
    const [low, high, quota, lowerError, upperError] = pace.edges;
    if (quota !== undefined) {
      const projected = (window.used_percent - pace.baseline) + pace.gross + rate * (Math.min(horizon, remaining) / 3600);
      const bp = error => {
        const value = (projected + error) / quota * 10000;
        return Math.sign(value) * Math.round(Math.abs(value));
      };
      if (bp(upperError) > high) return 'pacing';
      underuse ||= bp(lowerError) < low;
      continue;
    }
    const cost = window.used_percent + pace.gross + Math.min(horizon, remaining) * rate / 3600;
    if (cost > high) return 'pacing';
    underuse ||= cost < low;
  }
  return underuse ? 'underuse' : 'admit';
}
const undecided = (reason, { stop = null, grants = [] } = {}) => ({ reason, spent: null, stop, grants });
const grantRecord = ({ row, ...grant }) => grant;
const replayGrant = grant => ({ reason: 'existing-grant', grants: [grantRecord(grant)] });
const dispatchRefused = reason => ({ reason, grants: [] });
function check(request, { book, peers, actor, head: { decision } }, entries, input) {
  const { rows, records, stageOnce } = book, task = rows.get(actor.task);
  if (!task) return { reason: 'unknown-task' };
  const previous = task.shadow ?? {};
  const hold = reason => undecided(reason, request ? { stop: previous.stop } : previous);
  if (!peers) return hold('unknown-clock');
  const bindings = bookGrants([...records, ...peers]), ids = Map.groupBy(bindings, grant => grant.id);
  let binding, retry;
  if (request) {
    if (!text(request.id) || !/^[a-z0-9][\w-]*$/i.test(request.id) || !recoverable(request))
      return hold('reservation');
    binding = digest([scopeOf(actor), task.declaration, request], canonical);
    const matches = ids.get(request.id);
    if (matches) {
      [retry] = matches;
      if (matches.length !== 1 || retry.row !== task || retry.binding !== binding) return dispatchRefused('reservation');
      if (retry.receipt) return replayGrant(retry);
    }
    if ([...ids].some(([id, grants]) => !text(id) || grants.length > 1)) return hold('unknown-clock');
    if (!valid({ operator: integer, revert: value => value === null || valid({ at: integer }, value),
      coverage: value => ['healthy', 'lost'].includes(value), queued: value => typeof value === 'boolean' }, decision))
      return hold('unknown-policy');
  }
  if (!entries) return;
  if (!input) return hold('unknown-policy');
  const { now, policy } = input, { size, accounts } = task.declaration;
  if (!positive(size)) return { reason: 'unknown-size' };
  const model = clock(bindings, task, previous, input);
  if (!model) return hold('unknown-clock');
  const { runs, latest, roster, amounts } = model;
  if (request) for (const { id, availability, visitor } of roster.values()) {
    if (availability !== 'stopped' && !latest.has(id) && (visitor !== true || ids.has(id))) return hold('unknown-clock');
  }
  const windows = account => new Map(accounts?.[account]?.map(name => [name, meter(input, account, name)]));
  const kept = bindings.filter(grant => grant.row === task);
  const spent = kept.reduce((sum, grant) => sum + (grant.spent ?? amounts.get(grant) ?? 0), amounts.get(task) ?? 0);
  const remaining = Math.max(0, size - spent);
  const occupied = latest.size;
  const dispositions = input.dispositions;
  for (const [id, receipt] of dispositions instanceof Map ? dispositions : []) {
    const grant = latest.get(id), list = runs.get(id);
    if (grant?.row !== task || !grant.binding) continue;
    if (!openRun(list) && receipt?.binding === grant.binding && recoverable(receipt) &&
        (receipt.kind === 'terminal' || receipt.kind === 'no-effect' && receipt.fenced === true &&
          !list.some(run => run.seq > grant.cut.cursor))) {
      Object.assign(grant, { receipt, spent: amounts.get(grant) ?? 0 });
      latest.delete(id);
    }
  }
  const own = kept.filter(grant => latest.get(grant.id) === grant);
  const depleted = own.some(grant => [...windows(grant.account).values()].some(exhausted));
  const stop = previous.stop ?? (spent >= 2 * size ? 'twice-size' : depleted ? 'exhausted' : null);
  const verdict = request && !retry?.receipt ? stop ? 'stop-pending' : admission(task, rows, { ...input, request, actor }, decision,
    latest.size - (retry ? 1 : 0), remaining, windows(request.account), roster.get(request.id)) : 'observed';
  const admitted = verdict === 'admit' || verdict === 'underuse', fresh = admitted && !retry;
  for (const { id, account } of own) {
    const at = openRun(runs.get(id))?.idle, session = roster.get(id);
    if (session?.activity !== 'idle' || !['idle', 'turn_ended'].includes(session.live_activity?.state) || !may(task, ['running']) ||
        !Number.isFinite(at) || now - at < policy.stallSeconds ||
        [...windows(account).values()].some(window => !window || exhausted(window))) continue;
    stageOnce(entries, incident(task, ['stall', id, at], { reason: 'stall', session: id, at }));
  }
  const grants = kept.map(grantRecord);
  if (fresh) {
    const { events, cursor } = input.events.result, event = mark(events, cursor);
    grants.push({ id: request.id, account: request.account, binding, intent: request, revision: decision.revision,
      at: now, pricedAt: input.pricedAt ?? now, underuse: verdict === 'underuse', cut: { cursor, ...(event && { event }) } });
  }
  const shadow = { at: now, grants, stop };
  if (entries.length || (fresh || latest.size < occupied || stop !== (previous.stop ?? null) || !request) && !same(previous, shadow)) entries.push({ ...task, shadow });
  if (retry) return admitted || retry.receipt ? replayGrant(retry) : dispatchRefused(verdict);
  return { reason: admitted ? 'admit' : verdict, underuse: verdict === 'underuse', spent, atSize: remaining === 0, stop,
    grants: request ? fresh ? grants.slice(-1) : [] : grants };
}
export function landingEvidence(d, hull, base, tree) {
  if (hull?.verdict !== 'pass' || !treeMatches(hull.base, base, true) || !treeMatches(hull.candidate, tree, true) ||
      !Array.isArray(d.paths) || Object.getPrototypeOf(hull.deltas ?? []) !== Object.prototype ||
      !hull.paths.every(path => path !== '.hull/score.json' && d.paths.includes(path))) return false;
  if (!Object.keys(hull.deltas).length || !d.components.every(name => Object.hasOwn(hull.deltas, name))) return false;
  return Object.entries(hull.deltas).every(([name, delta]) =>
      ['total', 'production', 'tests'].every(key => Number.isSafeInteger(delta?.[key]) &&
        (d.components.includes(name) ? delta[key] <= (d.positive?.[name]?.[key] ?? 0) : delta[key] === 0)));
}
function hullProof(cwd, candidate, expected, result, declaration) {
  const run = (bin, args) => execFileSync(bin, args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  const rev = ref => run('git', ['rev-parse', '--verify', ref]).trim();
  try {
    const checker = fileURLToPath(new URL('../.hull/hull.mjs', import.meta.url));
    if (hash(readFileSync(checker)) !== declaration.checker || rev('HEAD^{commit}') !== candidate) return false;
    const hull = JSON.parse(run(process.execPath, [checker, 'check', '--base', expected]));
    return rev('HEAD^{commit}') === candidate && landingEvidence(declaration, hull, rev(expected + '^{commit}^{tree}'), rev(result + '^{commit}^{tree}'));
  } catch { return false; }
}
async function preservation(task, native) {
  const { id, owner } = task;
  const proof = structuredClone(await native.preservation(id, owner));
  if (owner && owns(id, owner, proof) && valid(preservationShape, proof))
    return { ...proof, kind: 'retire', resources: proof.resources.filter(resource => owns(id, owner, resource)) };
}
async function clean(task, native, intent) {
  for (const resource of intent.plan.resources) {
    const current = await preservation(task, native);
    if (!current?.resources.some(item => same(item, resource)) || !await native.remove(resource)) return 'refused';
  }
  return 'cleaned';
}
async function authorize(task, rows, input, native) {
  if (input.kind === 'retire') return preservation(task, native);
  const review = rows.get(input.review);
  if (task.state !== 'reviewed' || !approved(task, review)) return;
  const { declaration: d } = task;
  if (input.kind === 'close') return !d.sha && sha256(input.artifact) && input.artifact === review.artifact ? input.artifact : undefined;
  const { expected, result } = review;
  if (!d.ref || !native.cwd || !oid(expected) || !oid(result) || expected === result || await native.target(d.ref) !== expected ||
      !checksPassed(await native.gate(result), result, d.checks) || !hullProof(native.cwd, d.sha, expected, result, d)) return;
  return { kind: 'land', ref: d.ref, expected, result };
}
const boundTask = row => row.kind === 'task' ? row.id : row.parent;
const recordIdentity = row => text(row?.id) && text(row.kind) && row.id.length <= 120 &&
  row.id.match(reference)?.[0] === row.id && row.id.startsWith(row.kind + ':');
const protectedFields = ['actions', 'shadow', 'judgments', 'holder', 'approver'];
function rowBook({ rows: records, revision, owner }, actor, publish) {
  const owned = row => boundTask(row) === actor.task;
  const rows = new Map(records.filter(owned).map(row => [row.id, row]));
  const stageOnce = (entries, row) => !rows.has(row.id) && entries.push(row);
  const cas = expected => requireThat(expected === revision, 'revision conflict');
  async function save(entries) {
    const inserted = entries.filter(row => !rows.has(row.id));
    for (const row of entries) rows.set(row.id, { ...row, revision: revision + 1 });
    records = [...records.map(row => owned(row) ? rows.get(row.id) : row), ...inserted.map(row => rows.get(row.id))];
    await publish({ owner, revision: revision + 1, rows: records });
    return ++revision;
  }
  function write(expected, row) {
    cas(expected);
    requireThat(recordIdentity(row), 'invalid record identity');
    const prior = rows.get(row.id), root = rows.get(actor.task);
    const isTask = row.kind === 'task';
    requireThat(isTask ? actor.role === 'lead' && row.id === actor.task && row.owner === actor.worker && row.parent === undefined :
      root && (row.parent === undefined || row.parent === actor.task) && (row.owner === undefined || row.owner === actor.worker));
    if (isTask && (!valid(taskShape, row) || (prior && !same(prior.declaration, row.declaration))))
      throw Error('invalid task declaration or state');
    if (isTask && row.state !== prior?.state && ['landed', 'closed'].some(state => state === row.state || state === prior?.state))
      throw Error('terminal state requires an action receipt');
    requireThat(!isTask || row.state !== 'reviewed' || prior?.state === 'reviewed');
    requireThat(protectedFields.every(key => !Object.hasOwn(row, key) || same(row[key], prior?.[key])) &&
      (!Object.hasOwn(row, 'hold') || same(row.hold, prior?.hold)), 'protected record field');
    const signed = row.kind === 'decision' && row.state === 'approved';
    const approver = signed ? actor.subject : undefined;
    requireThat(signed ? ['lead', 'reviewer'].includes(actor.role) && actor.approval === digest([expected, row]) &&
      approved(root, { ...row, approver }) : actor.role !== 'reviewer' && !prior?.approver, 'approval requires a bound signer');
    if (row.kind === 'question' && !valid(questionShape, row)) throw Error('question needs opening time and default');
    if (prior?.kind === 'question') requireThat(row.opened === prior.opened && same(row.default, prior.default) &&
      (row.deadline === prior.deadline || row.deadline > (prior.deadline ?? prior.opened + 1800000)), 'question terms are frozen');
    if (row.deadline !== undefined && !Number.isFinite(row.deadline)) throw Error('deadline must be a finite timestamp');
    if (row.deadline > row.opened + 1800000 && !row.reason?.trim()) throw Error('extended deadline needs a reason');
    const entry = { ...row, ...(!isTask && { parent: actor.task }),
      ...Object.fromEntries(protectedFields.map(key => [key, prior?.[key]])), approver,
      hold: (prior?.holder || actor.role !== 'lead') ? prior?.hold : row.hold };
    return save(signed && row.result && root.state === 'ready' ? [entry, { ...root, state: 'reviewed' }] : [entry]);
  }
  return { rows, records, stageOnce, save, write, cas };
}
const scopeOf = ({ project, lead, task }) => [project, lead, task];
const nativeValue = (proof, { key, grant, digest }) =>
  same(proof?.key, key) && same(proof.grant, grant) && proof.digest === digest ? proof.value : undefined;
const fileIdentity = ({ dev, ino }) => [dev, ino];
const regular = stat => stat.isFile() && stat.nlink === 1;
function directory(path, identity) {
  const stat = lstatSync(path);
  requireThat(stat.isDirectory() && realpathSync(path) === path && same(identity, fileIdentity(stat)), 'registered directory unavailable');
}
function withFile(path, flags, run) {
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | flags);
  try { return run(fd); } finally { closeSync(fd); }
}
const read = (path, expectedHash) => withFile(path, constants.O_NONBLOCK, fd => {
  requireThat(regular(fstatSync(fd)), 'unverified file');
  const bytes = readFileSync(fd);
  requireThat(expectedHash === undefined || hash(bytes) === expectedHash, 'bootstrap digest changed');
  return JSON.parse(bytes);
});
const sync = path => withFile(path, 0, fsyncSync);
function replace(path, value, cut, verify) {
  const temporary = path + '.tmp';
  rmSync(temporary, { force: true });
  writeFileSync(temporary, JSON.stringify(value), { flag: 'wx', mode: 0o600 });
  cut(path, 'write');
  sync(temporary);
  cut(path, 'file-sync');
  let grant;
  try { grant = verify?.(); } catch (error) {
    rmSync(temporary, { force: true });
    throw error;
  }
  renameSync(temporary, path);
  cut(path, 'rename');
  try { sync(dirname(path)); } catch (error) {
    if (!grant) throw error;
    grant.trace = { syncError: error.message };
    return;
  }
  cut(path, 'directory-sync');
}
const fields = (value, schema) => plain(value) && Object.keys(value).every(key => Object.hasOwn(schema, key)) && valid(schema, value);
const integer = value => Number.isSafeInteger(value) && value >= 0;
function workspaceDisk(disk, root, source) {
  try {
    const { boot, now, sample } = disk.read();
    if ([root, source, boot].every(text) && valid({ root, source, boot, complete: true, bytes: integer }, sample) &&
        ordered(0, sample.startedAt, sample.finishedAt, now) && sample.finishedAt - sample.startedAt < 45 &&
        now - sample.startedAt < 180) return sample.bytes > 50 * 2 ** 30 ? diskOverrun : undefined;
  } catch {}
  return closedWindow;
}
const pace = { baseline: value => ordered(0, value, 100), gross: value => ordered(0, value), edges: value => Array.isArray(value) && value.every(Number.isFinite) && (value.length === 2 || value.length === 5 && positive(value[2]) && value[0] <= value[1] && value.slice(0, 2).every(Number.isSafeInteger)), until: integer, cycle: text };
const accountPolicy = { windows: value => plain(value) && Object.entries(value).every(([name, row]) => ['five_hour', 'seven_day'].includes(name) && fields(row, pace)) };
const configSchema = { slots: value => integer(value) && value > 0, stallSeconds: integer,
  accounts: value => plain(value) && Object.entries(value).every(([id, row]) => /^[\w-]+:[\w-]+$/.test(id) && fields(row, accountPolicy)) };
function bootstrap(root, cut, roster) {
  requireThat(sha256(cut) && sha256(roster), 'unbound bootstrap');
  const value = read(join(root, 'bootstrap-' + cut), cut);
  requireThat(fields(value, { roster, policy: value => fields(value, configSchema),
    judge: value => fields(value, { model: sha256, policy: sha256 }) }), 'invalid bootstrap policy');
  return value;
}
function validateBook(book, owner, tasks) {
  const rows = book?.rows;
  requireThat(plain(book) && same(book.owner, owner) && integer(book.revision) && Array.isArray(rows) &&
    rows.every(row => recordIdentity(row) && integer(row.revision) && row.revision <= book.revision), 'invalid owner book');
  const roots = new Map(rows.filter(row => row.kind === 'task').map(row => [row.id, row]));
  requireThat([...roots.values()].every(row => row.parent === undefined && valid(taskShape, row)), 'invalid task root');
  requireThat(new Set(rows.map(row => JSON.stringify([boundTask(row), row.id]))).size === rows.length &&
    rows.every(row => roots.has(boundTask(row)) && roots.get(boundTask(row)).owner === tasks.get(boundTask(row))?.worker), 'ambiguous owner book');
  return book;
}
const judgeBinding = ({ project, lead, task, turn, cut }, reply, issuer, judge) =>
  ({ project, lead, task, turn, reply, issuer, config: cut, ...judge });
const checkedEvidence = (proof, binding, replyHash) => valid(binding, proof) && proof.digest === replyHash &&
  Array.isArray(proof.records) && proof.records.every(row => Array.isArray(row) && row.length === 3 &&
    text(row[0]) && integer(row[1]) && sha256(row[2])) && Array.isArray(proof.receipts) && proof.receipts.every(sha256);
function importBook(legacy, owner, registration, judgeAt) {
  requireThat(integer(legacy?.revision) && Array.isArray(legacy.rows) && legacy.rows.every(recordIdentity), 'invalid legacy revision');
  let held = false;
  const rows = legacy.rows.map(row => {
    const binding = registration.binding(row), { task, approver } = binding ?? {};
    requireThat(same([binding?.project, binding?.lead], owner) && registration.tasks.has(task) &&
      (row.kind === 'task' ? row.id === task && row.parent === undefined : row.parent === undefined || row.parent === task), 'unverified legacy owner');
    requireThat(row.kind !== 'decision' || row.state !== 'approved' || text(approver) &&
      (row.approver === undefined || row.approver === approver), 'unverified legacy approval');
    const actions = row.actions?.map(action => {
      const grant = binding.action?.(action);
      requireThat(grant == null || Array.isArray(grant) && grant.length === 6 && grant[5] != null &&
        grant[1] === registration.tasks.get(task).worker && grant[2] === action.input?.kind &&
        [grant[0], grant[3], grant[4]].every(text) && action.digest === digest(action.input), 'unverified legacy grant');
      return { ...action, grant: grant ?? null };
    });
    const pins = new Map(), judgments = row.judgments?.map(entry => {
      const { proof, reply, digest: replyHash } = entry, grant = binding.judgment?.(entry);
      const [project, lead] = owner, { config, turn, reply: replyId } = proof ?? {};
      requireThat(row.kind === 'task' && text(row.owner) && text(grant) && (entry.grant === undefined || entry.grant === grant) &&
        entry.claim === undefined && entry.outcome === undefined && [turn, replyId].every(text) &&
        same(entry.key, [project, lead, task, 'judge', turn, replyId]) &&
        typeof reply === 'string' && digest(reply) === replyHash &&
        checkedEvidence(proof, judgeBinding({ project, lead, task, turn, cut: config }, replyId, row.owner, judgeAt(config)), replyHash),
        'unverified legacy judgment');
      held ||= (pins.get(turn) ?? config) !== config;
      pins.set(turn, config);
      return { ...entry, grant };
    });
    return { ...row, ...(row.kind !== 'task' && { parent: task }), ...(approver && row.kind === 'decision' && { approver }),
      ...(actions && { actions }), ...(judgments && { judgments }) };
  });
  return { book: validateBook({ owner, revision: legacy.revision, rows }, owner, registration.tasks), held };
}
const headChanged = Symbol();
const roles = new Map(Object.entries({
  lead: 'read write check expire act release', worker: 'read write act', reviewer: 'write',
  hook: 'expire stop', scheduler: 'check expire', replay: 'act judge', operator: 'hold release',
}).map(([role, verbs]) => [role, verbs.split(' ')]));
function enrolled(entries) {
  const owners = new Map([...entries].map(([key, { binding, offlineImport, ...record }]) =>
    [key, { ...structuredClone(record), binding, offlineImport }]));
  const projects = new Map();
  for (const [key, { aliases, cwd, cut, roster }] of owners) {
    const owner = JSON.parse(key);
    requireThat(Array.isArray(owner) && owner.length === 2 && owner.every(text) &&
      aliases.has(cwd) && sha256(cut) && sha256(roster), 'invalid owner registration');
    for (const alias of aliases.values()) {
      const directoryKey = JSON.stringify(alias), [project] = owner;
      requireThat(!projects.has(directoryKey) || projects.get(directoryKey) === project, 'ambiguous project registration');
      projects.set(directoryKey, project);
    }
  }
  return owners;
}
export function helm(host, credential) {
  const { root } = host, [identity, lock] = structuredClone([host.identity, host.lock]);
  const lockPath = join(root, 'helm.lock');
  const disk = host.disk, { root: diskRoot, source } = disk ?? {};
  const pinned = () => {
    directory(root, identity);
    requireThat(same(lock, fileIdentity(lstatSync(lockPath))), 'host lock replaced');
  };
  const authority = host.reservations;
  const sharedRoot = authority?.root === root && same([authority.identity, authority.lock], [identity, lock]);
  const owners = enrolled(host.owners);
  const current = () => {
    const { owners, ...decision } = authority.current() ?? {};
    if (owners instanceof Map) return { owners: enrolled(owners), decision: structuredClone(decision) };
  };
  const edit = (verb, input, run, launch) => {
    const snapshot = structuredClone(input);
    directory(root, identity);
    return locked(lockPath, lock, async () => {
      launch?.timely();
      const actor = structuredClone(await (launch
        ? Promise.race([host.authenticate(credential, launch.signal), launch.elapsed])
        : host.authenticate(credential)));
      launch?.timely();
      requireThat(roles.get(actor?.role)?.includes(verb) && text(actor.subject));
      if (launch) {
        const [id, request] = snapshot;
        requireThat(id === actor.task && actor.observation === digest(request ?? null) && (!request || actor.role === 'lead'));
      }
      const head = launch && sharedRoot && current();
      if (launch && !head) throw headChanged;
      const live = async () => {
        requireThat(same(actor, await host.authenticate(credential)));
        pinned();
      };

      const owner = scopeOf(actor).slice(0, 2), ownerKey = JSON.stringify(owner);
      const registration = (head?.owners ?? owners).get(ownerKey), task = registration?.tasks.get(actor.task);
      requireThat(scopeOf(actor).every(text) && text(task?.worker) && actor.worker === task.worker &&
        (actor.role !== 'lead' || actor.subject === actor.lead) &&
        (!['worker', 'hook'].includes(actor.role) || actor.subject === actor.worker));
      const cwd = actor.cwd ?? registration.cwd;
      requireThat(registration.aliases.has(cwd));
      directory(cwd, registration.aliases.get(cwd));
      pinned();
      sync(root);
      const { cut, roster, history } = registration, active = !launch && bootstrap(root, cut, roster);
      const rosterAt = config => config === cut ? roster : history?.get(config);
      const judgeAt = config => config === cut ? active.judge : bootstrap(root, config, rosterAt(config)).judge;
      const path = join(root, bookName(ownerKey));
      const publish = async next => {
        if (!launch) {
          await host.beforeWrite?.();
          await live();
        }
        replace(path, next, host.cut ?? (() => {}), launch?.verify);
      };
      let book, importHeld = false;
      try { book = validateBook(read(path), owner, registration.tasks); } catch (error) {
        if (error.code !== 'ENOENT' || !registration.offlineImport) throw error;
        requireThat((actor.role === 'lead' && verb === 'read') || (verb === 'stop' && actor.enrollment === 'shadow'));
        ({ book, held: importHeld } = importBook(await registration.offlineImport(), owner, registration, judgeAt));
        requireThat(importHeld === (verb === 'stop'), importHeld ? 'legacy book held: judge binding changed' : undefined);
        if (!importHeld) await publish(book);
      }
      return run(snapshot, rowBook(book, actor, publish), actor, live, { registration, cwd, rosterAt, judgeAt, importHeld, ownerKey, head });
    }, launch?.signal);
  };
  async function launchCheck(id, request) {
    const deadline = Math.min(performance.now() + 500, host.checkDeadline?.() ?? Infinity);
    const result = await bounded(deadline, async (signal, elapsed) => {
      const timely = () => {
        if (signal.aborted || !(performance.now() < deadline)) throw closedWindow;
      };
      timely();
      request = structuredClone(request);
      const launch = { signal, elapsed, timely };
      const inspect = run => edit('check', [id, request], (_, book, actor, _live, { ownerKey, head }) =>
        run({ actor, book, head, peers: peerBooks(root, head.owners, ownerKey) }), launch);
      async function attempt() {
        const initial = await inspect(view => view);
        const early = check(request, initial);
        if (early) return early;
        const { actor, head } = initial, { decision } = head;
        const { policy } = bootstrap(root, decision.cut, decision.roster);
        const observed = structuredClone(await host.observe(structuredClone(actor), structuredClone(request), signal, structuredClone(decision)));
        const input = sha256(decision.revision) && observed?.revision === decision.revision && { ...observed, policy };
        timely();
        const proposed = [];
        check(request, initial, proposed, input);
        if (proposed.length) await host.beforeWrite?.(signal);
        timely();
        return inspect(async view => {
          requireThat(same(actor, view.actor));
          if (!same(head, view.head)) throw headChanged;
          const entries = [], result = check(request, view, entries, input);
          if (entries.length && !proposed.length) throw closedWindow;
          const admitted = result.reason === 'admit', retry = result.reason === 'existing-grant' && !result.grants[0].receipt;
          const plan = (admitted || retry) && input.source.plan;
          launch.verify = () => {
            pinned();
            const reason = (admitted || plan) && workspaceDisk(disk, diskRoot, source);
            if (!same(head, current())) throw headChanged;
            if (plan) {
              let position;
              try { position = authority.planHead(); } catch {}
              if (!same(position, plan.head)) throw planUnavailable;
            }
            timely();
            if (reason) throw reason;
            return admitted && result;
          };
          if (entries.length) await view.book.save(entries);
          else if (retry) launch.verify();
          else timely();
          return result;
        });
      }
      return attempt().catch(error => error === headChanged ? attempt() : Promise.reject(error));
    }, closedWindow).catch(reason => {
      if (reason === headChanged) return undecided('unknown-policy');
      if (reason === closedWindow || reason === diskOverrun || reason === planUnavailable) return reason;
      throw reason;
    });
    if (result === closedWindow) setImmediate(async () => {
      try { await disk?.refresh?.(); } catch {}
    });
    if (typeof result === 'symbol') return { reason: result.description };
    const late = performance.now() >= deadline;
    if (result.reason === 'admit' && (late || result.trace)) result.trace = { ...result.trace, late };
    return result;
  }
  return {
    read: id => edit('read', id, (id, { rows }) => rows.get(id)),
    write: (expected, row) => edit('write', [expected, row], (input, book) => book.write(...input)),
    hold: (expected, reason) => edit('hold', [expected, reason], ([expected, reason], { rows, save, cas }, actor) => {
      cas(expected);
      const task = rows.get(actor.task);
      requireThat(task && text(reason) && (!task.holder || task.holder === actor.subject));
      return save([{ ...task, hold: reason, holder: actor.subject }]);
    }),
    release: expected => edit('release', expected, (expected, { rows, save, cas }, actor) => {
      cas(expected);
      const task = rows.get(actor.task);
      requireThat(task?.hold && (task.holder ? task.holder === actor.subject && actor.role === 'operator' : actor.role === 'lead'));
      return save([{ ...task, hold: undefined, holder: undefined }]);
    }),
    check: launchCheck,
    expire: (id, now) => edit('expire', [id, now], ([id, now], { rows, save }, actor) => {
      requireThat(id === actor.action && Number.isFinite(now) && now === actor.now);
      const row = rows.get(id);
      if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
        return save([{ ...row, state: 'expired', resolution: row.default }]);
    }),
    stop: (id, replyId, reply) => edit('stop', [id, replyId, reply], async ([id, replyId, reply], { rows, save, stageOnce }, actor, live,
        { registration, rosterAt, judgeAt, importHeld }) => {
      const task = rows.get(id), { grant, protocol } = actor, replyHash = typeof reply === 'string' && digest(reply);
      requireThat(id === actor.task && task && text(replyId) && replyHash && text(actor.turn) &&
        protocol === 'v1' && protocol === registration.tasks.get(id).protocol && same(actor.reply, [replyId, replyHash]), 'unbound shadow reply');
      const shadow = actor.enrollment === 'shadow', turnKey = [...scopeOf(actor), 'judge', actor.turn], key = [...turnKey, replyId];
      const turnEntries = task.judgments?.filter(item => same(item.key.slice(0, 5), turnKey)) ?? [];
      requireThat(shadow || actor.enrollment === 'legacy' && actor.cut === undefined && !turnEntries.length, 'unbound shadow reply');
      let proof;
      if (shadow) {
        requireThat(sha256(actor.roster) && actor.roster === rosterAt(actor.cut), 'unbound bootstrap');
        const judge = judgeAt(actor.cut), binding = judgeBinding(actor, replyId, actor.subject, judge);
        requireThat(text(grant), 'unbound shadow reply');
        proof = structuredClone(await host.checkedReply?.(structuredClone(actor)));
        await live();
        requireThat(checkedEvidence(proof, binding, replyHash), 'unbound shadow reply');
        const previous = turnEntries.find(item => same(item.key, key));
        requireThat(importHeld ? previous : turnEntries.every(item => valid(judge, item.proof) && item.proof.config === actor.cut), 'judge binding changed');
        if (previous) {
          requireThat(previous.grant === grant);
          requireThat(previous.digest === replyHash, 'reply changed');
          requireThat(same(previous.proof, proof), 'evidence changed');
          return { ...previous.result, hold: importHeld ? previous.result.hold || 'HOLD' : previous.result.hold, correction: null };
        }
      }
      let hold = task.hold;
      const resolved = new Set(), entries = [];
      for (const { 0: sentence, index } of reply.matchAll(/[^;\r\n]+?(?:[.!?](?=["'”’\x60)\]]*(?:\s|$))|(?=[;\r\n]|$))/g)) {
        const refs = sentence.match(reference) ?? [];
        const held = operatorHold.test(sentence);
        if (!refs.length && !held && !signal.test(sentence)) continue;
        const known = refs.filter(ref => rows.has(ref));
        for (const ref of known) resolved.add(ref);
        const state = known.length && known.length === refs.length ? 'resolved' : 'unresolved';
        if (stageOnce(entries, incident(task, proof ? [...key, index] : [replyId, index], { state, index, span: reply })) && held) hold ||= 'HOLD';
      }
      const unresolved = entries.some(entry => entry.state === 'unresolved');
      const result = { resolved: [...resolved], hold, correction: unresolved ? 'Record a disposition for captured candidates.' : null };
      if (proof) entries.push({ ...task, hold, judgments: [...task.judgments ?? [], { key, grant, digest: replyHash, proof, reply, result }] });
      else if (hold !== task.hold) entries.push({ ...task, hold });
      if (entries.length) await save(entries);
      return result;
    }),
    judge: async (id, replyId) => {
      let release, work = Promise.resolve();
      const step = (finish, reader) => edit('judge', [id, replyId], async ([id, replyId], { rows, save }, actor, live, { rosterAt, judgeAt }) => {
        requireThat(actor.operation === 'judge' && actor.issuer === actor.worker &&
          text(actor.grant) && sha256(actor.roster) && actor.roster === rosterAt(actor.cut));
        const task = rows.get(id), key = [...scopeOf(actor), 'judge', actor.turn, replyId];
        const intent = task?.judgments?.find(item => same(item.key, key));
        requireThat(intent?.grant === actor.grant && same(actor.reply, [replyId, intent.digest]) &&
          checkedEvidence(intent.proof, judgeBinding(actor, replyId, actor.issuer, judgeAt(actor.cut)), intent.digest));
        const { reply, proof, grant, claim, outcome } = intent, binding = { key, digest: digest([key, reply, proof, grant], canonical), grant };
        requireThat((claim === undefined || claim === binding.digest) && (!finish || claim === finish.claim && same(actor, reader)));
        if (outcome || (!finish && !(release = await locked(root, identity)))) return { outcome };
        const entry = { ...intent, claim: binding.digest, ...finish };
        if (finish || !claim) await save([{ ...task, judgments: task.judgments.map(item => item === intent ? entry : item) }]);
        return finish ?? { binding, reply, proof, actor, live };
      });
      try {
        const { binding, reply, proof, actor, live, outcome } = await step();
        if (!binding) return outcome;
        const { config, model, policy } = proof, unavailable = { unavailable: true };
        const deadline = performance.now() + 1000;
        const observed = await bounded(deadline, signal => work = (async () => {
          const timely = () => !signal.aborted && performance.now() < deadline;
          await live();
          const bridge = timely() && host.native(structuredClone(actor));
          const call = (method, ...args) => timely() ? bridge[method](...args, signal) : undefined;
          const snapshot = receipt => receipt?.value === null || plain(receipt?.value) ? nativeValue(structuredClone(receipt), binding) : undefined;
          const receive = async receipt => snapshot(typeof receipt?.then === 'function' ? await receipt : receipt);
          let value = await receive(call('lookup', structuredClone(binding)));
          if (value === null && timely() && await host.permits(binding.grant, [...binding.key], binding.digest)) {
            await live();
            value = await receive(call('submitOnce', structuredClone(binding), structuredClone({ reply, proof })));
          }
          return fields(value, { config, model, policy, complete: value => typeof value === 'boolean' }) && timely() ? value : unavailable;
        })().catch(() => unavailable), unavailable);
        return (await step({ outcome: observed, claim: binding.digest }, actor)).outcome;
      } finally { if (release) void work.then(release); }
    },
    act: (id, actionId, input) => edit('act', [id, actionId, input], async ([id, actionId, snapshot], { rows, save }, actor, live, { cwd }) => {
      const { kind } = snapshot ?? {};
      const replay = actor.role === 'replay', issuer = replay ? actor.issuer : actor.subject;
      const protectedAction = ['land', 'close', 'retire'].includes(kind);
      requireThat(id === actor.task && actionId === actor.action && text(actionId) && actor.operation === kind &&
        (protectedAction ? actor.role === 'lead' || replay : kind === 'work') && [issuer, actor.turn, actor.grant].every(text));
      const task = rows.get(id);
      requireThat(task?.kind === 'task', 'task unavailable');
      const actions = task.actions ?? [], action = actions.find(action => action.id === actionId);
      const key = [...scopeOf(actor), 'act', actionId], inputHash = digest(snapshot);
      const grant = [issuer, actor.worker, kind, actor.turn, actor.grant, actor.legacy ?? null];
      requireThat(!replay || action);
      if (action && action.grant === null) return;
      requireThat(action ? same(action.grant, grant) && (!action.key || same(action.key, key)) : actor.legacy === undefined);
      let intent = action ?? { id: actionId, key, grant, digest: inputHash, input: snapshot };
      requireThat(intent.digest === inputHash, 'action input changed');
      if (intent.receipt != null) return intent.receipt;
      const adapter = host.native(actor);
      const call = async (method, step, ...args) => {
        await live();
        const binding = { key: [...key, ...step], digest: inputHash, grant };
        const proof = await adapter[method](structuredClone(binding), ...args);
        await live();
        return nativeValue(proof, binding);
      };
      const permit = async () => requireThat(await host.permits(structuredClone(grant), [...key], inputHash));
      const native = { cwd, target: ref => call('target', ['target', ref], ref),
        gate: sha => call('gate', ['gate', sha], sha), preservation: (id, owner) => call('preservation', ['preservation'], id, owner),
        remove: async resource => { await permit(); return call('remove', ['remove', resource.id], structuredClone(resource)); } };
      const update = (entry, state = task.state) => save([{ ...task, state, actions: action ?
        actions.map(item => item.id === actionId ? entry : item) : [...actions, entry] }]);
      if (protectedAction && actions.some(item => item !== action && item.plan != null && item.receipt == null)) return;
      let receipt = action ? await call('lookup', []) : null;
      if (receipt === null) {
        if (task.hold) throw Error('work held');
        await permit();
        const plan = protectedAction ? await authorize(task, rows, snapshot, native) : undefined;
        if (protectedAction && (!plan || (action && !same(plan, intent.plan)))) {
          if (action) await update({ ...intent, receipt: 'refused' });
          return 'refused';
        }
        if (kind === 'close') {
          await update({ ...intent, receipt: plan }, 'closed');
          return plan;
        }
        if (plan) intent = { ...intent, plan };
        if (!action) await update(intent);
        await permit();
        receipt = kind === 'retire' ? await clean(task, native, intent) : await call('run', [], structuredClone(intent.plan ?? intent.input));
      }
      if (receipt == null) return receipt;
      const landed = kind === 'land' && receipt !== 'refused';
      if (landed && (receipt !== intent.plan.result || await native.target(intent.plan.ref) !== receipt)) return;
      await update({ ...intent, receipt }, landed ? 'landed' : task.state);
      return receipt;
    }),
  };
}
