import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import {
  closeSync, constants, fstatSync, fsyncSync, lstatSync, openSync, readdirSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync,
} from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual as same } from 'node:util';
async function locked(path, identity, run) {
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  const worker = run === undefined;
  let status;
  try {
    const stat = fstatSync(fd);
    requireThat((worker ? stat.isDirectory() : regular(stat)) && same(identity, fileIdentity(stat)), 'host lock replaced');
    const child = spawn('flock', ['-x', ...(worker ? ['-n', '-E', '75'] : ['-w', '10']), '3'], { stdio: ['ignore', 'ignore', 'ignore', fd] });
    [status] = await once(child, 'exit');
    if (status === 0) return worker ? () => closeSync(fd) : await run();
    requireThat(worker && status === 75, 'host lock unavailable');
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
const fresh = (at, now, limit) => ordered(at, now) && now - at <= limit;
const positive = value => Number.isFinite(value) && value > 0;
const hasBoundaries = account => typeof account === 'string' && account.startsWith('claude:');
const exhausted = window => window?.used_percent === 100;
const may = (task, states) => !task.hold && states.includes(task.state);
const owns = (id, owner, record) => record?.task === id && record.owner === owner;
const valid = (shape, value) => Object.entries(shape).every(([key, rule]) =>
  typeof rule === 'function' ? rule(value?.[key]) : rule === value?.[key]);
const taskShape = { declaration: Boolean, state: state => states.includes(state) };
const questionShape = { opened: Number.isFinite, default: value => value !== undefined };
const windowShape = { fresh: true, cycle: cycle => typeof cycle === 'string' && Boolean(cycle),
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
  if (valid(windowShape, window) && fresh(window.observed_at, now, 120) &&
      window.cycle_started_at <= window.observed_at && now < window.resets_at && ordered(0, window.used_percent, 100)) return window;
}
const openRun = list => list.at(-1)?.end === undefined ? list.at(-1) : undefined;
const mark = (history, n) => history[n - 1] && [history[n - 1].seq, history[n - 1].session_id, history[n - 1].at];
const terminal = row => ['landed', 'closed', 'dropped'].includes(row.state);
function incarnations(history, sids, observed) {
  const runs = new Map([...sids].map(id => [id, []])), last = new Map();
  for (const { session_id: id, provider, kind, at, seq, detail } of history) {
    const list = runs.get(id), open = list && openRun(list);
    if (!list) continue;
    if (provider !== 'claude' || !ordered(at, observed) || at < (last.get(id) ?? at)) return;
    last.set(id, at);
    if (open) open.idle = ['session_started', 'session_ended', 'turn_started', 'compacted'].includes(kind) ? undefined :
      ['idle', 'turn_completed'].includes(kind) ? open.idle ?? at : open.idle;
    if (kind === 'session_started' && !['compact', 'clear'].includes(detail?.source)) {
      if (!['startup', 'resume'].includes(detail?.source) || open) return;
      list.push({ start: at, seq });
    } else if (kind === 'session_ended' && detail?.reason !== 'clear') {
      if (!['prompt_input_exit', 'logout'].includes(detail?.reason) || !open) return;
      open.end = at;
    }
  }
  return runs;
}
const byCut = (a, b) => a.cut.cursor - b.cut.cursor || a.at - b.at;
function spend(grants, runs, t, closed) {
  const total = new Map();
  for (const [id, list] of runs) {
    const owned = grants.filter(grant => grant.id === id).sort(byCut);
    for (const { start, end, seq } of list) {
      if (closed && !(end <= t)) continue;
      let from = start;
      for (let k = owned.findLastIndex(grant => grant.cut.cursor < seq); k < owned.length; k++) {
        const to = Math.min(Math.max(owned[k + 1]?.at ?? Infinity, from), end ?? t, t);
        if (k >= 0 && to > from) total.set(owned[k].row, (total.get(owned[k].row) ?? 0) + to - from);
        from = Math.max(from, to);
      }
    }
  }
  return total;
}
// Interim entry: complete history from seq 1 (length === cursor, contiguous) is the completeness test.
// A run is identified by sid, start time and account, and Codex is refused, until the certified run table ships.
function clock(books, task, previous, { state, events, now }) {
  const { snapshot, sessions } = state?.result ?? {};
  const { cursor, events: history } = events?.result ?? {};
  const observed = snapshot?.observed_at;
  if (snapshot?.fresh !== true || !fresh(observed, now, 30) || now < previous.at || !valid({ gap: false, more: false }, events?.result) ||
      !Array.isArray(history) || history.length !== cursor || !Array.isArray(sessions) || history.some((event, index) => event.seq !== index + 1)) return;
  const grants = books.flat().flatMap(row => (row.shadow?.grants ?? Object.entries(row.shadow?.owned ?? {}).map(([id, claim]) =>
    ({ id, account: claim.account, at: claim.at, cut: { cursor: claim.after, event: mark(history, claim.after) } }))).map(grant => ({ ...grant, row })));
  const runs = incarnations(history, new Set(grants.map(grant => grant.id)), observed);
  const latest = new Map(grants.sort(byCut).map(grant => [grant.id, grant]));
  if (!runs || !grants.every(({ account, cut }) => hasBoundaries(account) && cut?.cursor <= history.length && same(cut.event, mark(history, cut.cursor))) ||
      ![...runs].every(([id, list]) => {
        const open = openRun(list), session = sessions.find(row => row.id === id);
        return open ? session?.availability === 'running' && session.active_since === open.start && session.account_id === latest.get(id).account :
          !session || session.availability === 'stopped';
      })) return;
  const legacy = previous.owned && Object.values(previous.owned);
  if (legacy && ((spend(grants, runs, previous.at, true).get(task) ?? 0) < (previous.completed ?? 0) ||
      (spend(grants, runs, previous.at).get(task) ?? 0) < task.declaration.size - Math.min(...legacy.map(claim => claim.remaining)))) return;
  return { grants, runs, latest, spent: spend(grants, runs, now) };
}
function peerBooks(root, owners, own) {
  const files = new Set(readdirSync(root).filter(name => /^book-.+\.json$/.test(name))), books = [];
  for (const [key, { offlineImport, tasks }] of owners) {
    files.delete('book-' + hash(key) + '.json');
    if (key === own) continue;
    try { books.push(validateBook(read(join(root, 'book-' + hash(key) + '.json')), JSON.parse(key), tasks).rows); } catch (error) {
      if (error.code !== 'ENOENT' || offlineImport) return;
    }
  }
  return files.size ? undefined : books;
}
const checksPassed = (gate, sha, checks) => Boolean(sha && gate?.sha === sha &&
  valid({ passed: Array.isArray }, gate) && Array.isArray(checks) && checks.length && checks.every(check => gate.passed.includes(check)));
const approved = (task, decision) => decision?.kind === 'decision' && decision.parent === task.id && text(decision.approver) &&
  decision.state === 'approved' && same(decision.declaration, task.declaration);
function admission(task, rows, { now, request: { id, account, scope }, source, state, policy, running, resetReceipts },
  claims, latest, left, remaining, windows, resets, records) {
  const { declaration } = task;
  if (!may(task, ['declared', 'running'])) return 'held';
  if (!approved(task, rows.get(source?.approval)) || !declaration.scope || !same(scope, declaration.scope)) return 'scope';
  if (!declaration.tree || !declaration.target || source?.target !== declaration.target ||
      source.hull?.verdict !== 'pass' || !treeMatches(source.hull.candidate, declaration.tree) ||
      !treeMatches(source.hull.base, source.target) || !checksPassed(source.gate, declaration.sha, declaration.checks)) return 'evidence';
  if (!/^[a-z0-9][\w-]*$/i.test(id ?? '') || claims.has(id) || !Number.isInteger(policy?.slots) ||
      claims.size >= policy.slots || remaining <= 0 || latest.get(id)?.at >= now ||
      state.result.sessions.some(session => session.id === id && session.availability !== 'stopped')) return 'reservation';
  const { band, internal_reset_epoch: plan, resets_left, windows: pacing } = policy.accounts?.[account] ?? {};
  const { id: review, rate } = declaration.rateReview ?? {};
  if (!windows?.size || !review || !positive(rate)) return 'unknown-policy';
  if ([...windows.values()].includes(undefined)) return 'unknown-window';
  const weekly = windows.get('seven_day');
  const receipt = resetReceipts?.[account];
  const intents = records.map(row => row.shadow?.resets?.[account]).filter(Boolean);
  if (intents.some(intent => !intent.confirmed && (receipt?.at !== intent.at || receipt.account_id !== account ||
      !['reset', 'alreadyRedeemed'].includes(receipt.outcome) || !weekly ||
      weekly.cycle !== receipt.cycle || weekly.cycle === intent.cycle))) return 'reset-unconfirmed';
  if (resets[account]) resets[account].confirmed = true;
  if (plan != null && !ordered(now, plan)) return 'plan-missed';
  if (now === plan) return exhausted(weekly) && resets_left?.seven_day > 0 &&
    !intents.some(intent => intent.at === plan) ? 'reset-due' : 'reset-ineligible';
  if ([...windows.values()].some(exhausted)) return 'exhausted';
  const priced = row => ({ remaining: left(row), rate: row.declaration?.rateReview?.id && row.declaration.rateReview.rate });
  const work = new Map([[id, { remaining, rate }],
    ...[...claims].flatMap(([session, grant]) => grant.account === account ? [[session, priced(grant.row)]] : [])]);
  const active = (running ?? []).filter(session => session.account_id === account);
  if (active.some(({ id, remaining, rate }) => !text(id) || !ordered(0, remaining) ||
      (work.has(id) && rate !== undefined && rate !== work.get(id).rate))) return 'unknown-policy';
  for (const { id, remaining, rate } of active)
    work.set(id, { remaining: Math.max(work.get(id)?.remaining ?? 0, remaining), rate: Math.max(work.get(id)?.rate ?? 0, rate ?? 0) });
  if (state.result.sessions.some(row => row.availability === 'running' && (!text(row.account_id) || (row.account_id === account && !work.has(row.id)))) ||
      [...work.values()].some(row => !positive(row.rate) || !ordered(0, row.remaining))) return 'unknown-policy';
  if (!Array.isArray(band) || band.length !== 2 || !band.every(Number.isFinite) || band[0] < 0 || band[1] < band[0]) return 'unknown-policy';
  let underuse = false;
  for (const [name, window] of windows) {
    const pace = pacing?.[name];
    if (!pace || pace.cycle !== window.cycle || !ordered(0, pace.baseline, window.used_percent) ||
        !positive(pace.quota) || !Number.isFinite(pace.until)) return 'unknown-policy';
    const horizon = Math.min(pace.until, window.resets_at, name === 'seven_day' ? plan ?? Infinity : Infinity) - now;
    if (horizon <= 0) return 'unknown-policy';
    const cost = [...work.values()].reduce((sum, row) => sum + Math.min(horizon, row.remaining) * row.rate / 3600, window.used_percent);
    if (cost > Math.min(100, pace.baseline + band[1] * pace.quota)) return 'pacing';
    underuse ||= cost < pace.baseline + band[0] * pace.quota;
  }
  return underuse ? 'underuse' : 'admit';
}
async function check(id, input, { rows, records, save, stageOnce }, peers) {
  const task = rows.get(id);
  if (task?.kind !== 'task') return { reason: 'unknown-task' };
  const { now, request, policy } = input;
  const previous = task.shadow ?? {};
  const { size, accounts } = task.declaration;
  if (!positive(size)) return { reason: 'unknown-size' };
  const model = peers && clock([records, ...peers], task, previous, input);
  if (!model || (request && !hasBoundaries(request.account)))
    return { reason: 'unknown-clock', spent: null, stop: previous.stop ?? null, grants: previous.grants ?? [] };
  const { grants, runs, latest } = model, { sessions } = input.state.result, history = input.events.result.events;
  const windows = account => new Map(accounts?.[account]?.map(name => [name, meter(input, account, name)]));
  const spent = model.spent.get(task) ?? 0, remaining = Math.max(0, size - spent);
  const left = row => Math.max(0, row.declaration?.size - (model.spent.get(row) ?? 0));
  const claims = new Map([...latest].filter(([sid, { cut, row }]) =>
    openRun(runs.get(sid)) || !terminal(row) && !runs.get(sid).some(run => run.seq > cut.cursor)));
  const own = [...claims.values()].filter(grant => grant.row === task);
  const depleted = own.some(grant => [...windows(grant.account).values()].some(exhausted));
  const stop = previous.stop ?? (spent >= 2 * size ? 'twice-size' : depleted ? 'exhausted' : null);
  const entries = [];
  for (const { id, account } of own) {
    const at = openRun(runs.get(id))?.idle, session = sessions.find(row => row.id === id);
    if (session?.activity !== 'idle' || !['idle', 'turn_ended'].includes(session.live_activity?.state) || !may(task, ['running']) ||
        !Number.isFinite(at) || !Number.isFinite(policy?.stallSeconds) || now - at < policy.stallSeconds ||
        [...windows(account).values()].some(window => !window || exhausted(window))) continue;
    stageOnce(entries, incident(task, ['stall', id, at], { reason: 'stall', session: id, at }));
  }
  const resets = structuredClone(previous.resets ?? {});
  const measured = windows(request?.account);
  const verdict = request ? stop ? 'stop-pending' : admission(task, rows, input, claims, latest, left, remaining, measured, resets, records) : 'observed';
  const admitted = verdict === 'admit' || verdict === 'underuse';
  if (verdict === 'reset-due') resets[request.account] = { at: now, cycle: measured.get('seven_day').cycle };
  const kept = grants.filter(grant => grant.row === task).map(({ row, ...grant }) => grant);
  if (admitted) kept.push({ id: request.id, account: request.account, at: now, cut: { cursor: history.length, event: mark(history, history.length) } });
  const shadow = { at: now, grants: kept, resets, stop };
  if (entries.length || !same(previous, shadow)) await save([...entries, { ...task, shadow }]);
  return { reason: admitted ? 'admit' : verdict, underuse: verdict === 'underuse', spent, atSize: remaining === 0, stop, grants: kept };
}
export function landingEvidence(d, hull, base, tree) {
  if (hull?.verdict !== 'pass' || !treeMatches(hull.base, base, true) || !treeMatches(hull.candidate, tree, true) ||
      !Array.isArray(hull.paths) || !Array.isArray(d.paths) || Object.getPrototypeOf(hull.deltas ?? []) !== Object.prototype ||
      !hull.paths.every(path => path !== '.hull/score.json' && d.paths.includes(path))) return false;
  if (!Object.keys(hull.deltas).length || !Array.isArray(d.components) || !d.components.every(name => Object.hasOwn(hull.deltas, name))) return false;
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
function replace(path, value, cut) {
  const temporary = path + '.tmp';
  rmSync(temporary, { force: true });
  writeFileSync(temporary, JSON.stringify(value), { flag: 'wx', mode: 0o600 });
  cut(path, 'write');
  sync(temporary);
  cut(path, 'file-sync');
  renameSync(temporary, path);
  cut(path, 'rename');
  sync(dirname(path));
  cut(path, 'directory-sync');
}
const fields = (value, schema) => plain(value) && Object.keys(value).every(key => Object.hasOwn(schema, key)) && valid(schema, value);
const integer = value => Number.isSafeInteger(value) && value >= 0;
const optional = rule => value => value === undefined || rule(value);
const pace = { baseline: value => ordered(0, value, 100), quota: value => positive(value) && value <= 100, until: integer, cycle: text };
const accountPolicy = { band: value => Array.isArray(value) && value.length === 2 && ordered(0, ...value),
  internal_reset_epoch: optional(integer), resets_left: optional(value => fields(value, { seven_day: integer })),
  windows: value => plain(value) && Object.entries(value).every(([name, row]) => ['five_hour', 'seven_day'].includes(name) && fields(row, pace)) };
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
const roles = new Map(Object.entries({
  lead: 'read write check expire act release', worker: 'read write act', reviewer: 'write',
  hook: 'expire stop', scheduler: 'check expire', replay: 'act judge', operator: 'hold release',
}).map(([role, verbs]) => [role, verbs.split(' ')]));
export function helm(host, credential) {
  const { root, identity, lock } = structuredClone({ root: host.root, identity: host.identity, lock: host.lock });
  const lockPath = join(root, 'helm.lock');
  const pinned = () => {
    directory(root, identity);
    requireThat(same(lock, fileIdentity(lstatSync(lockPath))), 'host lock replaced');
  };
  const owners = new Map([...host.owners].map(([key, { binding, offlineImport, ...record }]) =>
    [key, { ...structuredClone(record), binding, offlineImport }]));
  const projects = new Map();
  for (const [key, { aliases, cwd, cut, roster }] of owners) {
    const owner = JSON.parse(key);
    requireThat(Array.isArray(owner) && owner.length === 2 && owner.every(text) &&
      aliases.has(cwd) && sha256(cut) && sha256(roster), 'invalid owner registration');
    for (const alias of aliases.values()) {
      const directoryKey = JSON.stringify(alias), project = owner[0];
      requireThat(!projects.has(directoryKey) || projects.get(directoryKey) === project, 'ambiguous project registration');
      projects.set(directoryKey, project);
    }
  }
  const edit = (verb, input, run) => {
    const snapshot = structuredClone(input);
    directory(root, identity);
    return locked(lockPath, lock, async () => {
      const actor = structuredClone(await host.authenticate(credential));
      requireThat(roles.get(actor?.role)?.includes(verb) && text(actor.subject));
      const live = async () => {
        requireThat(same(actor, await host.authenticate(credential)));
        pinned();
      };
      const owner = scopeOf(actor).slice(0, 2), ownerKey = JSON.stringify(owner);
      const registration = owners.get(ownerKey), task = registration?.tasks.get(actor.task);
      requireThat(scopeOf(actor).every(text) && text(task?.worker) && actor.worker === task.worker &&
        (actor.role !== 'lead' || actor.subject === actor.lead) &&
        (!['worker', 'hook'].includes(actor.role) || actor.subject === actor.worker));
      const cwd = actor.cwd ?? registration.cwd;
      requireThat(registration.aliases.has(cwd));
      directory(cwd, registration.aliases.get(cwd));
      pinned();
      sync(root);
      const { cut, roster, history } = registration, active = bootstrap(root, cut, roster);
      const rosterAt = config => config === cut ? roster : history?.get(config);
      const judgeAt = config => config === cut ? active.judge : bootstrap(root, config, rosterAt(config)).judge;
      const path = join(root, 'book-' + hash(ownerKey) + '.json');
      const publish = async next => {
        await host.beforeWrite?.();
        await live();
        replace(path, next, host.cut ?? (() => {}));
      };
      let book, importHeld = false;
      try { book = validateBook(read(path), owner, registration.tasks); } catch (error) {
        if (error.code !== 'ENOENT' || !registration.offlineImport) throw error;
        requireThat((actor.role === 'lead' && verb === 'read') || (verb === 'stop' && actor.enrollment === 'shadow'));
        ({ book, held: importHeld } = importBook(await registration.offlineImport(), owner, registration, judgeAt));
        requireThat(importHeld === (verb === 'stop'), importHeld ? 'legacy book held: judge binding changed' : undefined);
        if (!importHeld) await publish(book);
      }
      return run(snapshot, rowBook(book, actor, publish), actor, live, { registration, active, cwd, rosterAt, judgeAt, importHeld });
    });
  };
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
    check: (id, request) => edit('check', [id, request], async ([id, request], book, actor, live, { active: { policy } }) => {
      requireThat(id === actor.task && actor.observation === digest(request ?? null) && (!request || actor.role === 'lead'));
      if (!book.rows.has(id)) return { reason: 'unknown-task' };
      const observed = structuredClone(await host.observe(actor, structuredClone(request)));
      await live();
      return check(id, { ...observed, request, policy }, book, peerBooks(root, owners, JSON.stringify(scopeOf(actor).slice(0, 2))));
    }),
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
        const { config, model, policy } = proof, abort = new AbortController(), unavailable = { unavailable: true };
        const { signal } = abort, timeout = 1000, deadline = performance.now() + timeout;
        const timer = setTimeout(() => abort.abort(), timeout), timely = () => !signal.aborted && performance.now() < deadline;
        work = (async () => {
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
        })().catch(() => unavailable);
        const observed = await Promise.race([work, new Promise(resolve => signal.addEventListener('abort', () => resolve(unavailable), { once: true }))]);
        clearTimeout(timer);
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
