import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import childProcess from 'node:child_process';
import { createHash } from 'node:crypto';
import fs, { lstatSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { tmpdir } from 'node:os';
import { setTimeout as delay } from 'node:timers/promises';
import { after, test } from 'node:test';
import { helm, landingEvidence } from '../src/helm.mjs';
const resultHold = { resolved: [], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' };
const task = { id: 'task:1', kind: 'task', state: 'declared', owner: 'agent', declaration: { scope: 'proof' } };
const question = { id: 'question:1', kind: 'question', state: 'open', opened: 0, default: 'continue' };
const denied = run => rejects(run, /scope unavailable/);
const hash = bytes => createHash('sha256').update(bytes).digest('hex'), sha = value => hash(JSON.stringify(value));
const cases = {
  'record revision, frozen declaration and question expiry': async ({ f }) => {
    await rejects(f.write(0, { ...task, hold: 'stale' }), /revision conflict/);
    await rejects(f.write(1, { ...task, declaration: { scope: 'changed' } }), /invalid task declaration/);
    for (const id of ['x', 'question:1 x', 'question:' + 'a'.repeat(120), 'promise:1']) await rejects(f.write(1, { ...question, id }),
      /invalid record identity/);
    for (const deadline of ['tomorrow', Infinity, NaN, 1800001]) await rejects(f.write(1, { ...question, deadline }),
      deadline === 1800001 ? /needs a reason/ : /finite timestamp/);
    const writer = f.bind({ approval: sha([1, question]) });
    f.host.beforeWrite = writer.revoke;
    await denied(writer.write(1, question));
    f.host.beforeWrite = undefined;
    await f.write(1, question);
    for (const [action, at, now] of [['question:2', 1800000, 1800000], [question.id, Infinity, Infinity],
      [question.id, 1, 1800000]]) await denied(f.bind({ action, now: at }).expire(question.id, now));
    for (const [now, revision] of [[1799999, undefined], [1800000, 3]]) equal(await f.bind({ action: question.id, now }).expire(question.id, now), revision);
    deepEqual(f.book.rows.map((row, index) => index ? [row.state, row.resolution] : row), [{ ...task, revision: 1 }, ['expired', 'continue']]);
    await denied(f.write(3, { ...task, state: 'reviewed' }));
    await f.write(3, { ...task, state: 'ready' });
    await f.write(4, { ...approval, declaration: task.declaration, result: 'r' });
    equal(f.row.state, 'reviewed');
  },
  'frozen action input and concurrent retry': async ({ f, act, intent, native }) => {
    const input = { kind: 'work', settings: { enabled: true } }, approved = structuredClone(input);
    f.host.beforeWrite = () => queueMicrotask(() => input.settings.enabled = false);
    for (const candidate of [input, approved]) equal(await act(candidate), undefined);
    await rejects(act(input), /action input changed/);
    native.lookup = async () => native.receipt ?? null;
    native.effect = async input => { input.settings.enabled = false; return native.receipt = await delay(30, 'done'); };
    const receipts = await Promise.all([act(approved), act(approved)]), saved = intent();
    deepEqual([saved.input, saved.receipt, native.runs, receipts], [approved, 'done', 2, ['done', 'done']]);
  },
  'retry recovers from the authoritative store after cache loss': async ({ f, act, intent, native, t }) => {
    equal(await act(), undefined);
    await faulted(t, 'rmSync', path => fs.symlinkSync(f.path, path), () => rejects(f.write(2, question), { code: 'EEXIST' }));
    await f.write(2, question);
    native.lookup = async () => 'recovered';
    equal(await act({ kind: 'work' }), 'recovered');
    deepEqual([intent().receipt, native.runs, f.book.rows[1].id], ['recovered', 1, question.id]);
  },
  'whole-reply capture, scoped references, HOLD and a protected operator hold': async ({ f, act, candidates }) => {
    await f.write(1, { id: 'promise:1', kind: 'promise', state: 'open' });
    const operator = f.bind({ role: 'operator', subject: 'operator' });
    for (const [actor, verb] of [[{ role: 'operator', subject: '' }, 'hold'], [{ subject: 'other' }, 'read'],
      [{ role: 'worker' }, 'read']]) await denied(f.bind(actor)[verb](...(verb === 'hold' ? [f.rev, 'protected'] : [task.id])));
    for (const [index, hold] of Array(2).fill(['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.',
      'Operator HOLD: do not deploy.']).flat().entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      const before = f.rev, held = index < 4 ? ['HOLD'] : ['protected', 'operator'];
      equal(await f.write(before, task), before + 1);
      if (index === 4) equal(await operator.hold(before + 1, 'protected'), before + 2);
      deepEqual([f.row.hold, (await f.bind().read(task.id)).holder], index < 4 ? [undefined, undefined] : held);
      deepEqual(await f.stop(String(index), reply), { resolved: ['promise:1'], hold: held[0], correction: resultHold.correction });
      const captured = f.book;
      equal((await f.stop(String(index), reply)).correction, null);
      deepEqual(f.book, captured);
      deepEqual(candidates().slice(index * 8).map(row => [row.state, row.span]), [['resolved', reply], ...Array(7).fill(['unresolved', reply])]);
      await rejects(act(), /work held/);
    }
    const { revision } = f.book;
    for (const actor of [{}, { role: 'operator', subject: 'other' }]) await denied(f.bind(actor).release(revision));
    deepEqual([await operator.release(revision), f.row.hold], [revision + 1, undefined]);
  },
};
const [account, alternate, codex] = ['claude:work', 'claude:personal', 'codex:work'],
  accounts = Object.fromEntries([account, alternate, codex].map(id => [id, ['seven_day']]));
const shadowTask = { ...task, state: 'running', declaration: { ...task.declaration, sha: 'source', tree: 'candidate', target: 'base',
  checks: ['unit'], accounts, size: 100, rateReview: { id: 'bound', rate: 360 } } };
const approval = { id: 'decision:approval', kind: 'decision', parent: task.id, state: 'approved', declaration: shadowTask.declaration };
const source = { approval: approval.id, target: 'base', hull: { verdict: 'pass', base: { tree: 'base' }, candidate: { tree: 'candidate' } },
  gate: { sha: 'source', passed: ['unit'] } };
const running = (id, active_since, account_id = account, activity = 'busy') => ({ id, account_id, active_since, activity, availability: 'running',
  live_activity: { state: activity === 'idle' ? 'turn_ended' : 'working' } });
const stopped = [{ id: 'a', account_id: account, availability: 'stopped' }];
const start = (id, at) => [id, 'session_started', at, { source: 'startup' }];
const stop = (id, at) => [id, 'session_ended', at, { reason: 'prompt_input_exit' }];
const history = [start('a', 110)], runA = [running('a', 110)];
const request = (id = 'a', target = account) => ({ id, account: target, scope: 'proof' });
const observe = (now, sessions = [], journal = [], { used = 0, plan, credit = 1, patch = {}, gap = false } = {}) => {
  const seven_day = patch && { fresh: true, observed_at: now, cycle: 'week', cycle_started_at: 1, resets_at: 1000, used_percent: used, ...patch };
  const pace = { band: [0.75, 1], internal_reset_epoch: plan, resets_left: { seven_day: credit },
    windows: { seven_day: { baseline: used, quota: 25, until: 1000, cycle: 'week' } } };
  const events = journal.map(([session_id, kind, at, detail = {}, provider = 'claude'], index) =>
    ({ seq: index + 1, session_id, provider, source: provider === 'claude' ? 'hook' : 'supervisor', kind, at, detail }));
  return {
    now, source, policy: { slots: 4, stallSeconds: 20, accounts: Object.fromEntries(Object.keys(accounts).map(id => [id, pace])) },
    usage: { result: { accounts: Object.keys(accounts).map(account_id => ({ account_id, meter: { windows: { seven_day } } })) } },
      state: { result: { snapshot: { observed_at: now, fresh: true }, sessions } },
    events: { result: { cursor: events.length, gap, more: false, events } },
  };
};
const idle = (now, used) => observe(now, [running('a', 110, account, 'idle')], [...history, ['a', 'turn_completed', 120]], { used });
const reset = (now, used, credit) => observe(now, [], [], { used, credit, plan: 101 });
const req = request(), noClock = 'unknown-clock';
const reserve = [observe(100), req, { reason: 'admit', underuse: true }];
const traces = {
  'fresh window admits and underuse advises': [reserve],
  'stale, null, future and inconsistent windows refuse': [{ observed_at: 79 }, null, { observed_at: 201 }, { cycle_started_at: 201 }, { cycle: null },
    { fresh: false }, { resets_at: 200 }, { used_percent: 101 }, { cycle_started_at: null }, { resets_at: '1000' }]
    .map(patch => [observe(200, [], [], { patch }), req, 'unknown-window']),
  'reservation and running identity count once': [reserve,
    [{ ...observe(110, runA, history), running: [{ id: 'a', account_id: account, remaining: 100 }] }, request('b'), 'admit']],
  'A-F2 a running incumbent needs a price and its fractional rate counts': [[observe(110, runA, history), request('b'), 'unknown-policy'],
    [{ ...observe(110, runA, history), running: [{ id: 'a', account_id: account, remaining: 100 }] }, request('b'), 'unknown-policy'],
    ...[720, 720.5].map(rate => [{ ...observe(110, runA, history), running: [{ id: 'a', account_id: account, remaining: 100, rate }] }, request('b'),
      'pacing'])],
  'a rebuilt log past a grant cut refuses': [[observe(115, stopped, [...history, stop('a', 114)]), request('b'), 'admit'],
    [observe(120, stopped, [...history, stop('a', 113)]), null, noClock],
      [observe(121, stopped, [...history, stop('a', 114)]), null, 'observed']],
  'reset requires recorded time, exhausted weekly window and stored reset': [
    [observe(100, [], [], { used: 100 }), req, 'exhausted'],
    [reset(100, 100), req, 'exhausted'],
    ...[reset(101, 0), reset(101, 100, 0)].map(input => [input, req, 'reset-ineligible']),
    ...['reset-due', 'reset-unconfirmed'].map(reason => [reset(101, 100), req, reason]),
    ...[{ at: 100 }, { account_id: alternate }, { outcome: 'no' }, { cycle: 'other' }, { cycle: 'week' },
      {}].map((bad, i) => [{ ...observe(102, [], [], { plan: 101,
      patch: { cycle: i === 4 ? 'week' : 'week2' } }),
        resetReceipts: { [account]: { at: 101, account_id: account, outcome: 'reset', cycle: 'week2', ...bad } } },
      req, i < 5 ? 'reset-unconfirmed' : 'plan-missed']), [reset(102, 0), req, 'plan-missed']],
  'usage below the pace baseline is unknown policy': [[observe(100, [], [], { used: 50, patch: { used_percent: 10 } }), request(),
    'unknown-policy']],
  'missed plan does not redeem': [[reset(102, 100), req, 'plan-missed']],
  'accounts without boundaries hold transfers with unknown time': [
    [observe(110, [running('a', 100, codex)], [['a', 'turn_started', 100, {}, 'codex']]), request('a', codex), { reason: noClock, spent: null }]],
  'concurrent runtime sums and compaction keeps counting': [reserve, [observe(100), request('b'), 'admit'],
    [observe(100), request('c'), 'pacing'],
    [observe(150, [...runA, running('b', 120)], [...history, start('b', 120), ['a', 'compacted', 125], ['a', 'session_started', 125, { source: 'compact' }]]),
      null, { spent: 70 }]],
  'event gap and backward time hold work': [reserve,
    ...[observe(101, [], [], { gap: true }), observe(99)].map(input => [input, request('b'), noClock])],
  'twice-size stop persists after restart and retains reservation until confirmed': [reserve,
    [observe(210, runA, history), null, { atSize: true }],
    [observe(310, runA, history), null, { stop: 'twice-size' }],
    [observe(311, stopped, history), null, { reason: noClock, spent: null, stop: 'twice-size' }],
    [observe(312, stopped, [...history, stop('a', 310)]), null, { stop: 'twice-size', spent: 200 }]],
  'paused and quota-wait do not stall': [reserve,
    ['paused'], [idle(140), null, { incidents: [] }],
    ['running'], [idle(141, 100), null, { incidents: [], stop: 'exhausted' }]],
  'active turn is not a stall': [reserve,
    [observe(140, runA, [...history, ['a', 'turn_completed', 115], ['a', 'turn_started', 116]]), null, { incidents: [] }]],
  'one incident per stall': [reserve, [idle(139), null, { incidents: [] }], ...[140, 141].map(now => [idle(now), null, { incidents: [['stall', 120]] }])],
};
for (const [name, trace] of Object.entries(traces)) cases[name] = async ({ f, candidates }) => {
  await f.write(1, approval);
  for (const [input, request, expected] of trace) {
    if (typeof input === 'string') { await f.write(f.rev, { ...shadowTask, state: input }); continue; }
    const actual = { ...await f.check(input, request), incidents: candidates().map(row => [row.reason, row.at]) };
    for (const [key, value] of Object.entries(typeof expected === 'string' ? { reason: expected } : expected)) deepEqual(actual[key], value, key);
  }
};
const repo = mkdtempSync(tmpdir() + '/hull-');
after(() => rmSync(repo, { recursive: true }));
const { execFileSync } = childProcess;
const shell = (bin, args) => execFileSync(bin, args, { cwd: repo, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
const git = (...args) => shell('git', ['-c', 'user.name=Helm', '-c', 'user.email=helm@example.com', ...args]);
git('clone', '-q', '--shared', '--no-checkout', import.meta.dirname + '/..', '.');
git('checkout', '-q', '--detach', 'b892ea15614ef7019addad91f2cc4e05fd419264');
const [previous, result] = git('rev-parse', 'HEAD^', 'HEAD').split('\n');
const moved = git('commit-tree', previous + '^{tree}', '-p', previous, '-m', 'target moved'),
  refreshed = git('commit-tree', 'HEAD^{tree}', '-p', moved, '-p', result, '-m', 'rebuilt merge');
const checker = import.meta.dirname + '/../.hull/hull.mjs', artifact = 'a'.repeat(64);
const hull = JSON.parse(shell(process.execPath, [checker, 'check', '--base', previous]));
const landing = { ...task.declaration, ref: 'refs/heads/main', sha: result, checker: hull.checker,
  paths: [...hull.paths, '.hull/score.json'], components: ['helm'], positive: hull.deltas, checks: ['unit'] };
for (const [name, patch, declaration = {}, accepted = false] of [
  ['refuses wrong base tree', { base: { ...hull.base, tree: hull.candidate.tree } }],
  ['refuses wrong candidate tree', { candidate: { ...hull.candidate, tree: hull.base.tree } }],
  ['refuses modified score baseline', { paths: ['.hull/score.json'] }],
  ['refuses missing delta', { deltas: undefined }],
  ['accepts measured zero delta', { deltas: { helm: { total: 0, production: 0, tests: 0 } } }, { components: [] }, true],
  ['refuses empty delta', { deltas: {} }, { components: [] }],
  ['refuses string paths', {}, { paths: hull.paths.map(path => 'x/' + path + '.bak').join(',') }],
  ['refuses unknown verdict', { verdict: 'unknown' }],
]) test('Hull ' + name, () => equal(landingEvidence({ ...landing, ...declaration }, { ...hull, ...patch }, hull.base.tree, hull.candidate.tree), accepted));
const retire = { input: { kind: 'retire' } };
const lifecycle = {
  'exact Hull and check receipts land': [[{}, result, 1, 'landed']],
  'moved target requires fresh approval and conditional update': [
    [{ at: moved }], [{ fresh: true, race: previous }, 'refused', 1], [{ at: moved, fresh: true, action: 'fresh' }, refreshed, 2, 'landed']],
  'checker binding survives matching approval': [[{ declaration: { checker: artifact } }]],
  'candidate must match before Hull': [[{ declaration: { sha: previous }, moveHead: true }]],
  'candidate must match after Hull': [[{ moveHead: true }]],
  'result tree must match actual merge': [[{ result: moved }]],
  'symbolic result refuses': [[{ result: 'HEAD' }]],
  'same-task approval required to land': [[{ parent: 'task:other' }]],
  'stale gate refuses': [[{ gateSha: previous }]],
  'supplied receipt cannot hide positive growth': [[{ declaration: { positive: {} }, input: { hull: { ...hull, deltas: {} } } }]],
  'supplied receipt cannot hide changed paths': [[{ declaration: { paths: [] }, input: { hull: { ...hull, paths: [] } } }]],
  'label and commit note alone refuse': [[{ input: { review: undefined, label: 'approved', note: 'Hull-New: helm allow' } }]],
  'interrupted landing stays unknown until receipt and target agree': [
    [{ lost: true }, null, 1], [{ action: 'second' }, null, 1], [{}, null, 1], [{ recover: true, observed: previous }, null, 1],
      [{ recover: true }, result, 1, 'landed']],
  'no-code close requires reviewed artifact hash': [undefined, hull.checker, artifact]
    .map(hash => [{ input: { kind: 'close', artifact: hash } }, ...(hash === artifact ? [artifact, 0, 'closed'] : [])]),
  'unknown retirement stop keeps files': [[{ ...retire, stop: 'unknown' }]],
  'retirement requires reachable commits and preserved work': [
    [{ ...retire, reachable: false }], [{ ...retire, work: 'dirty' }],
      [{ ...retire, work: 'saved' }, 'cleaned', 2]],
  'execution-time stop becomes unknown after intent': [[{ ...retire, loseStop: true }]],
  'execution-time owner changes before second removal': [[{ ...retire, transfer: true }, 'refused', 1]],
};
for (const [name, trace] of Object.entries(lifecycle)) cases[name] = async ({ f, act, intent, native, t }) => { const [[first]] = trace;
  if (first.moveHead) {
    t.mock.method(childProcess, 'execFileSync', (bin, ...args) => {
      const stdout = execFileSync(bin, ...args);
      if (bin === process.execPath) git('update-ref', 'HEAD', previous, result);
      return stdout;
    });
    syncBuiltinESMExports();
    t.after(() => unmock(t));
    t.after(() => git('update-ref', 'HEAD', result));
  }
  const declaration = first.input?.kind === 'close' ? task.declaration : { ...landing, ...first.declaration },
    review = { ...approval, declaration, expected: previous, result: first.result ?? result, parent: first.parent ?? task.id, artifact };
  await f.enroll([{ ...task, state: 'reviewed', declaration }, ...(first.parent ? [{ ...task, id: first.parent, declaration }] : []), review], 2);
  await rejects(f.write(2, { ...f.row, state: 'landed' }), /requires an action receipt/);
  const files = { owned: task.owner, next: task.owner, foreign: 'other', sibling: task.owner };
  let target = previous;
  for (const [step, receipt = 'refused', effects = 0, state = 'reviewed'] of trace) { target = step.at ?? target;
    const stop = () => step.loseStop && f.row.actions?.length ? undefined : step.stop ?? 'confirmed';
    if (step.fresh) {
      const revision = f.rev;
      equal(await f.write(revision, { ...review, expected: target, result: refreshed }), revision + 1);
    }
    native.gate = sha => ({ sha: step.gateSha ?? sha, passed: ['unit'] });
    native.target = () => step.observed ?? target;
    native.lookup = () => step.recover ? result : undefined;
    native.preservation = async () => ({ task: task.id, owner: task.owner, stop: stop(), reachable: step.reachable ?? true,
      work: step.work ?? 'clean', resources: Object.entries(files).map(([id, owner]) => ({ id, owner, task: id === 'sibling' ? 'task:2' : task.id })) });
    native.remove = async (_, resource) => { equal(intent().plan.kind, 'retire'); native.runs++;
      if (stop() !== 'confirmed' || files[resource.id] !== resource.owner || resource.id === 'sibling') return false;
      if (step.transfer) files.next = 'other';
      return delete files[resource.id];
    };
    native.effect = async effect => { target = step.race ?? target; if (target !== effect.expected) return 'refused';
      target = effect.result;
      return step.lost ? undefined : target;
      };
    equal(await act({ kind: 'land', review: review.id, ...step.input }, step.action), receipt ?? undefined);
    if (receipt === null) equal(f.row.actions[0].receipt, undefined);
    const owned = receipt === 'cleaned' ? [] : step.transfer ? ['next'] : ['owned', 'next'];
    deepEqual([f.row.state, native.runs, Object.keys(files)], [state, effects, [...owned, 'foreign', 'sibling']]);
  }
};
test('vendored Hull matches the pinned upstream bytes',
  () => equal(hash(readFileSync(checker)), 'f6e7bd24cd49edeab5f99c72f60e4fabc5cb2d2015d27f4c2a9ead95077ff5d6'));
const roster = sha('offline roster'), put = (path, value) => writeFileSync(path, JSON.stringify(value));
const identity = path => { const { dev, ino } = lstatSync(path); return [dev, ino]; }, ownerKey = actor => JSON.stringify([actor.project, actor.lead]);
const lead = { project: 'project', lead: 'lead', worker: task.owner, task: task.id, role: 'lead', subject: 'lead' };
const tag = ({ key, digest, grant }, value) => ({ key, digest, grant, value });
const unmock = t => { t.mock.restoreAll(); syncBuiltinESMExports(); };
const mockOnce = (t, method, fault) => { t.mock.method(fs, method, fault, { times: 1 }); syncBuiltinESMExports(); };
const faulted = async (t, method, fault, run) => { mockOnce(t, method, fault); try { return await run(); } finally { unmock(t); } };
function fixture(initial = [task]) {
  const root = mkdtempSync(repo + '/state-'), lock = root + '/helm.lock', leases = new Map(), owners = new Map();
  writeFileSync(lock, '');
  const host = { root, identity: identity(root), lock: identity(lock), owners, authenticate: token => leases.get(token), permits: () => true };
  const archive = (policy = observe(100).policy, judge = { model: sha('model'), policy: sha('rules') }) => {
    const manifest = { roster, policy, judge }, cut = sha(manifest), file = root + '/bootstrap-' + cut;
    put(file, manifest);
    return { manifest, cut, file };
  };
  const bookPath = actor => root + '/book-' + hash(ownerKey(actor)) + '.json';
  const path = bookPath(lead), read = (file = path) => JSON.parse(readFileSync(file));
  const bind = (patch = {}, opener = host) => {
    const token = Symbol();
    leases.set(token, { ...lead, ...patch });
    return { ...helm(opener, token), revoke: () => leases.delete(token) };
  };
  const reopen = (patch, key = ownerKey(lead)) => ({ ...host, owners: new Map(owners).set(key, { ...owners.get(key), ...patch }) });
  const offline = (rows = initial, revision = 1, actor = lead, binding = row =>
    ({ ...actor, task: row.parent ?? (row.kind === 'task' ? row.id : actor.task), approver: actor.subject }), patch) => {
    const key = ownerKey(actor), cwd = actor.cwd ?? repo;
    const tasks = new Map([...rows.filter(row => row.kind === 'task').map(row => [row.id, row.owner]), [actor.task, actor.worker]]
      .map(([id, worker]) => [id, { worker, protocol: 'v1' }]));
    owners.set(key, { cwd, aliases: new Map([[cwd, identity(cwd)]]), tasks, roster, cut: archive().cut });
    const offlineImport = () => ({ revision, rows: rows.map(row => row.revision === undefined ? { ...row, revision } : row) });
    return reopen({ offlineImport, binding, ...patch }, key);
  };
  const enroll = (rows, revision, actor = lead, binding) => bind(actor, offline(rows, revision, actor, binding)).read(actor.task);
  const write = (expected, row, patch) => bind({ approval: sha([expected, row]), ...patch }).write(expected, row);
  const act = (input = { kind: 'work' }, action = 'action', patch) => bind({ action, operation: input.kind,
    turn: 'turn', grant: action, ...patch }).act(patch?.task ?? lead.task, action, input);
  const stop = (reply, body, patch, opener) => bind({ role: 'hook', subject: lead.worker, protocol: 'v1',
    enrollment: 'legacy', turn: 'turn', reply: [reply, sha(body)], ...patch }, opener).stop(lead.task, reply, body);
  const check = (input, request, patch = {}) => bind({ observation: sha(request ?? null), ...patch }, {
    ...reopen({ cut: archive(input.policy).cut }, ownerKey({ ...lead, ...patch })), observe: () => input,
  }).check(patch.task ?? lead.task, request);
  return { host, archive, enroll, offline, reopen, read, get book() { return read(); }, get row() { return read().rows[0]; },
    get rev() { return read().revision; }, get bytes() { return readFileSync(path, 'utf8'); },
    path, bookPath, bind, write, act, stop, check };
}
const enrolledFixture = async (rows, revision) => {
  const f = fixture(rows);
  await f.enroll(rows, revision);
  return f;
};
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  const f = fixture([Object.hasOwn(traces, name) ? shadowTask : task]);
  const intent = (id = 'action') => f.row.actions.find(action => action.id === id);
  const native = { runs: 0, lookup: () => undefined,
    async run(id, input) { const saved = intent(id); deepEqual([input, saved.digest],
    [saved.plan ?? saved.input, sha(saved.input)]); native.runs++; return native.effect?.(input); } };
  f.host.native = () => Object.fromEntries(['run', 'lookup', 'target', 'gate', 'preservation', 'remove'].map(method =>
    [method, async (binding, ...args) => tag(binding, await native[method](
      ...(['run', 'lookup', 'remove'].includes(method) ? [binding.key[4]] : []), ...args))]));
  if (!Object.hasOwn(lifecycle, name)) await f.enroll();
  await prove({ f, act: f.act, candidates: () => f.book.rows.filter(row => row.kind === 'incident'), intent, native, t });
});
const otherTask = { ...shadowTask, id: 'task:other' };
test('same-task approval required to admit', async t => {
  const foreign = { ...approval, parent: otherTask.id };
  const original = await enrolledFixture([shadowTask, otherTask]), f = fixture([shadowTask, otherTask]);
  deepEqual([await original.write(1, foreign).catch(error => error.message), await original.write(1, foreign, { task: otherTask.id })],
    ['scope unavailable', 2]);
  const certified = original.book;
  await f.enroll(certified.rows, certified.revision);
  deepEqual(f.book, certified);
  const b = f.bind({ task: otherTask.id }), signed = { ...foreign, revision: 2, approver: lead.subject };
  deepEqual([await b.read(approval.id), await f.bind().read(approval.id)], [signed, undefined]);
  const native = f.host.native = t.mock.fn(), result = await f.check(observe(100), req);
  deepEqual([result.reason, result.grants, native.mock.callCount()], ['scope', [], 0]);
  deepEqual(await b.read(approval.id), signed);
});
test('legacy import refuses an orphan and uncertified evidence before publication', async () => {
  for (const row of [{ ...approval, parent: otherTask.id }, { ...question, parent: otherTask.id }, approval]) {
    const f = fixture([shadowTask]);
    await rejects(f.enroll([shadowTask, row], 1, lead, child => ({ ...lead, task: child.parent ?? task.id })),
      /unverified legacy owner|unverified legacy approval/);
    throws(f.read, { code: 'ENOENT' });
  }
});
test('caller, grant and scoped native receipt precede lookup and cached results', async () => {
  const f = fixture(), a = f.act, input = { kind: 'work' }, action = 'work';
  const b = { lead: 'other', subject: 'other', worker: 'second' }, project = { project: 'other-project', cwd: repo + '/clone' };
  git('clone', '-q', '--no-hardlinks', '--no-checkout', repo, project.cwd);
  const replay = { role: 'replay', subject: 'scheduler', issuer: lead.subject }, worker = { role: 'worker', subject: task.owner };
  const runs = [], lookups = [];
  let lookup = () => undefined;
  f.host.native = () => ({
    run: binding => { runs.push(binding); return tag(binding, runs.length === 1 ? undefined : 'other receipt'); },
    lookup: binding => { lookups.push(binding); return lookup(binding); },
  });
  await f.enroll();
  const first = f.bind({ action, operation: input.kind, turn: 'turn', grant: action }), before = f.rev;
  equal(await first.write(before, question), before + 1);
  equal(await a(input, action), undefined);
  await denied(a(input, action, { ...b, ...replay }));
  const other = { ...lead, ...b }, otherPath = f.bookPath(other);
  await f.enroll([], 0, other);
  equal(await f.bind(other).read(question.id), undefined);
  await f.write(0, { ...shadowTask, owner: other.worker }, other);
  const saved = f.bytes;
  for (const [row, patch] of [[{ ...question, parent: otherTask.id }, worker], [{ ...approval, parent: otherTask.id }], [task, worker],
    [{ ...task, id: 'task:2' }],
    [{ ...task, owner: 'other' }], [{ ...task, parent: task.id }], [{ ...question, owner: 'other' }]]) await denied(f.write(f.rev, row, patch));
  for (const [row, patch] of [[{ ...approval, declaration: task.declaration }, worker], [approval],
    [{ ...approval, declaration: task.declaration }, { approval: 'x' }],
    [question, { role: 'reviewer' }]]) await rejects(f.write(f.rev, row, patch), /bound signer/);
  await denied(a({ kind: 'retire' }, 'retire', worker));
  await f.check(observe(100), null, { ...b, role: 'scheduler' });
  for (const patch of [{ role: 'scheduler' }, { observation: 'x' }]) await denied(f.check(observe(100), req, patch));
  await denied(f.bind({ observation: sha(null) }, { ...f.host, observe: () => observe(100) }).check(question.id, null));
  const foreignBook = f.read(otherPath), registered = f.host.owners.get(ownerKey(lead));
  for (const cwd of ['linked-a', 'linked-b'].map(name => repo + '/' + name)) {
    git('worktree', 'add', '-q', '--detach', cwd);
    equal(git('-C', cwd, 'rev-parse', '--path-format=absolute', '--git-common-dir'), repo + '/.git');
    registered.aliases.set(cwd, identity(cwd));
    deepEqual(await f.bind({ cwd }).read(question.id), f.book.rows.find(row => row.id === question.id));
    await denied(f.check(observe(100), null, { ...b, cwd, role: 'scheduler' }));
  }
  const duplicate = new Map(f.host.owners).set(ownerKey({ ...lead, ...project }), registered);
  throws(() => f.bind({}, { ...f.host, owners: duplicate }), /ambiguous project registration/);
  deepEqual([runs.length, lookups.length, f.bytes, f.read(otherPath)], [1, 0, saved, foreignBook]);
  equal(await a(input, action, b), 'other receipt');
  await f.enroll([task], 1, { ...lead, ...project });
  equal(await a(input, action, project), 'other receipt');
  deepEqual(runs.map(run => run.key), [lead, other, { ...lead, ...project }].map(actor => [actor.project, actor.lead, task.id, 'act', action]));
  for (lookup of [() => tag(runs[1], 'foreign receipt'), binding => tag({ ...binding, key: [...binding.key, 'step'] }, 'wrong step')]) equal(await a(input,
    action), undefined);
  lookup = binding => tag(binding, null);
  f.host.permits = () => false;
  await denied(a(input, action));
  lookup = binding => tag(binding, 'scoped receipt');
  equal(await a(input, action, replay), 'scoped receipt');
  const settled = f.bytes, counts = [runs.length, lookups.length];
  for (const patch of [{ ...replay, issuer: 'other' }, { turn: 'other' }, { operation: 'land' }, { grant: 'other' }, { legacy: 'old' }, worker,
    { ...b, ...replay }, { task: otherTask.id }, { cwd: '/' }, { action: 'other' }])
    await denied(a(input, action, patch));
  equal(await a(input, action, replay), 'scoped receipt');
  first.revoke();
  for (const retry of [() => first.read(question.id), () => first.act(task.id, action, input)]) await denied(retry);
  deepEqual([f.rev, f.read(otherPath).revision, runs.length, lookups.length, f.bytes], [4, 4, ...counts, settled]);
  fs.linkSync(f.path, f.path + '.alias');
  await rejects(f.bind().read(task.id), /unverified file/);
  fs.unlinkSync(f.path + '.alias');
  fs.renameSync(f.path, f.path + '.saved');
  await rejects(f.bind().read(task.id), { code: 'ENOENT' });
  fs.renameSync(f.path + '.saved', f.path);
});
test('legacy action uses only a certified original namespace', async () => {
  const f = fixture(), input = { kind: 'work' }, old = { id: 'old', digest: sha(input), input };
  const grant = [lead.subject, lead.worker, 'work', 'turn', 'old', 'original-key'];
  await f.enroll([{ ...task, actions: [old] }], 8, lead, () => ({ ...lead, action: () => grant }));
  const before = f.bytes, lookups = [];
  f.host.native = () => ({ lookup: binding => { lookups.push(binding); return tag(binding, 'recovered'); } });
  for (const legacy of [undefined, 'rebound']) await denied(f.act(input, 'old', { legacy }));
  deepEqual([lookups, f.bytes], [[], before]);
  equal(await f.act(input, 'old', { legacy: grant.at(-1) }), 'recovered');
  deepEqual([lookups[0].grant, f.rev], [grant, 9]);
  const held = await enrolledFixture([{ ...task, actions: [old] }], 8);
  held.host.native = () => { throw Error('unknown old namespace reached native'); };
  equal(await held.act(input, 'old'), undefined);
  deepEqual(held.row.actions, [{ ...old, grant: null }]);
});
const cached = { ...resultHold, correction: null }, order = ['write', 'file-sync', 'rename', 'directory-sync'];
const cuts = [['write', false], ['file-sync', false], ['rename', false], ['rename', true], ['directory-sync', true], ['failed-sync', true]];
async function recovery(t, f, run, { old, next, result, replay = result }) {
  const restore = () => old === undefined ? rmSync(f.path, { force: true }) : writeFileSync(f.path, old);
  const read = () => fs.existsSync(f.path) ? f.bytes : undefined;
  for (const [phase, survives] of cuts) {
    restore();
    const calls = [], syncFails = phase === 'failed-sync';
    f.host.cut = (file, step) => { equal(file, f.path); calls.push(step);
      if (syncFails && step === 'rename') mockOnce(t, 'fsyncSync', fd => { equal(fs.fstatSync(fd).isDirectory(), true); throw Error('fsync failed'); });
      if (step === phase) throw Error('writer lost');
    };
    try { await rejects(run(), syncFails ? /fsync failed/ : /writer lost/); } finally { unmock(t); }
    const steps = order.slice(0, order.indexOf(syncFails ? 'rename' : phase) + 1);
    deepEqual([calls, read()], [steps, steps.includes('rename') ? next : old]);
    if (phase === 'rename' && !survives) restore();
    let commits = 0;
    f.host.cut = (_, step) => { if (step === 'directory-sync') commits++; };
    deepEqual([await run(), await run()], [survives ? replay : result, replay]);
    deepEqual([read(), commits], [next, Number(!survives)]);
  }
}
function checkedStop(f, row, reply = 'reply', judge, turn = 'first') {
  const { cut, manifest, file } = f.archive(undefined, judge), body = 'HOLD until review.';
  const evidence = { project: lead.project, lead: lead.lead, task: task.id, reply, issuer: lead.worker, config: cut, ...manifest.judge, turn, digest: sha(body),
    records: [[task.id, row.revision, sha(row)]], receipts: ['a', 'b', 'c'].map(sha) };
  const stop = (text = body, patch, opener) => f.stop(reply, text, { enrollment: 'shadow', grant: evidence.turn, turn: evidence.turn, cut, roster, ...patch },
    opener);
  return { cut, manifest, file, reply, body, evidence, stop };
}
for (const mixed of [false, true]) test(mixed ? 'mixed archived configurations hold the exact parent book and both Stop retries' :
  'exact parent Stop and charges survive interrupted owner import', async t => {
  const shadow = { at: 100, cursor: 0, completed: 0, owned: { legacy: { account, after: 0, at: 99, remaining: 100 } } };
  let legacy = { revision: 1, rows: [{ ...shadowTask, shadow, revision: 1 }] }, delivery;
  const f = fixture(), replies = mixed ? ['first',
    'second'].map(reply => checkedStop(f, legacy.rows[0], reply, { model: sha(reply), policy: sha('rules') })) : [checkedStop(f, legacy.rows[0])];
  const [{ body, stop, evidence: { turn: grant } }] = replies;
  const { helm: previous } = await import('data:text/javascript,' + encodeURIComponent(git('show', '2e2ca964a112cf3681ce4837af85576ed3b94627:src/helm.mjs')));
  const prior = previous({ read: () => legacy, write: (_, book) => { legacy = book; } }, f.path + '.parent', { checkedReply: () => delivery.evidence });
  for (const expected of [resultHold, cached]) for (delivery of replies) deepEqual(await prior.stop(task.id, delivery.reply, body), expected);
  const [row, capture] = legacy.rows, [judgment] = row.judgments;
  deepEqual([legacy.revision, ...row.judgments.map(entry => entry.grant)], [1 + replies.length, ...replies.map(() => undefined)]);
  const offline = (certified, patch) => f.offline(legacy.rows, legacy.revision, lead, record => ({ ...lead, task: record.parent ?? record.id,
    judgment: entry => certified && row.judgments.some(item => sha(entry) === sha(item)) ? grant : undefined }), patch);
  const enroll = certified => f.bind(lead, offline(certified)).read(task.id);
  f.host.checkedReply = actor => replies.find(entry => entry.reply === actor.reply[0])?.evidence;
  if (mixed) {
    const source = offline(true, { history: new Map(replies.map(entry => [entry.cut, roster])) });
    await rejects(f.bind(lead, source).read(task.id), /legacy book held/);
    for (const entry of replies) deepEqual(await entry.stop(body, {}, source), cached);
    await denied(stop(body, { grant: 'rebound' }, source));
  } else {
    const imported = { ...row, judgments: [{ ...judgment, grant }] }, next = { owner: [lead.project, lead.lead], revision: 2, rows: [imported, capture] };
    await recovery(t, f, () => enroll(true), { next: JSON.stringify(next), result: imported });
    deepEqual([await f.bind().read(task.id), await stop(), await stop()], [imported, cached, cached]);
    await denied(stop(body, { grant: 'rebound' }));
    equal(f.bytes, JSON.stringify(next));
    rmSync(f.path);
    await rejects(enroll(false), /unverified legacy judgment/);
  }
  throws(f.read, { code: 'ENOENT' });
});
test('shadow Stop commits checked capture and intent once', async t => {
  const f = await enrolledFixture();
  const old = f.bytes, { body, reply, cut, manifest, file, evidence, stop } = checkedStop(f, f.row);
  let commits = 0;
  await rejects(stop(), /unbound shadow reply/);
  equal(f.bytes, old);
  f.host.checkedReply = actor => ({ ...evidence, turn: actor.turn, digest: actor.reply[1] });
  await rejects(stop(body, { cut: undefined }), /unbound bootstrap/);
  await rejects(stop(body, { protocol: 'other' }), /unbound shadow reply/);
  deepEqual(await stop(), resultHold);
  const next = f.bytes, { revision: capturedRevision, rows: [held, capture] } = f.book;
  const key = turn => [lead.project, lead.lead, task.id, 'judge', turn, reply];
  const intent = { key: key(evidence.turn), grant: evidence.turn, digest: sha(body), proof: structuredClone(evidence), reply: body, result: resultHold };
  deepEqual(held, { ...JSON.parse(old).rows[0], revision: 2, hold: 'HOLD', judgments: [intent] });
  deepEqual([capturedRevision, capture.revision, capture.kind, capture.state, capture.index, capture.span], [2, 2, 'incident', 'unresolved', 0, body]);
  await recovery(t, f, stop, { old, next, result: resultHold, replay: cached });
  f.host.cut = (_, step) => { if (step === 'directory-sync') commits++; };
  await faulted(t, 'fsyncSync', () => { throw Error('observer sync failed'); }, () => rejects(stop(), /observer sync failed/));
  await rejects(stop('Changed'), /reply changed/);
  await denied(stop(body, { grant: 'other' }));
  for (const [record, field, message] of [...Object.keys(evidence.receipts).map(index => [evidence.receipts, index, /evidence changed/]),
    ...['config', 'model', 'policy', 'issuer'].map(field => [evidence, field, /unbound shadow reply/])]) {
    const original = record[field];
    record[field] = sha('rebound');
    await rejects(stop(), message);
    record[field] = original;
    }
  put(file, { ...manifest, judge: { ...manifest.judge, model: sha('replacement') } });
  await rejects(stop(), /bootstrap digest changed/);
  put(file, manifest);
  const replacement = f.archive(manifest.policy, { ...manifest.judge, model: sha('new model') });
  await rejects(stop(body, { cut: replacement.cut }), /unbound bootstrap/);
  const reopened = f.reopen({ cut: replacement.cut, history: new Map([[cut, roster]]) });
  deepEqual([await stop(body, {}, reopened), commits, f.bytes], [cached, 0, next]);
  Object.assign(evidence, replacement.manifest.judge, { config: replacement.cut });
  await rejects(stop(body, { cut: replacement.cut }, reopened), /judge binding changed/);
  evidence.turn = 'second';
  deepEqual(await stop(body, { cut: replacement.cut }, reopened), resultHold);
  const { revision, rows } = f.book, judgments = rows[0].judgments;
  deepEqual([commits, revision, rows.filter(row => row.kind === 'incident').length, judgments.length], [1, 3, 2, 2]);
  deepEqual([judgments[0], judgments[1].key], [intent, key('second')]);
});
async function queueJudge(f, turn, judge) {
  const x = checkedStop(f, f.row, 'reply', judge, turn), host = f.reopen({ cut: x.cut });
  deepEqual(await x.stop(undefined, {}, { ...host, cut: undefined, checkedReply: () => x.evidence }), resultHold);
  const bind = (patch, opener = host) => f.bind({ role: 'replay', subject: 'scheduler', issuer: lead.worker, operation: 'judge',
    cut: x.cut, roster, turn, grant: turn, reply: [x.reply, sha(x.body)], ...patch }, { ...f.host, owners: opener.owners });
  return { ...x, bind, judge: (...args) => bind(...args).judge(task.id, x.reply) };
}
test('judge claims off-lock, recovers both interruptions and settles the archived cut once', { timeout: 5000 }, async () => {
  const f = await enrolledFixture(), started = Promise.withResolvers(), proceed = Promise.withResolvers();
  const a = await queueJudge(f, 'first'), value = { config: a.cut, ...a.manifest.judge, complete: false };
  const [initial] = f.row.judgments, { key, grant } = initial, lookups = [], submissions = [], cuts = ['directory-sync', 'write'];
  const expected = { key, grant, digest: sha([key, a.body, Object.fromEntries(Object.entries(a.evidence).sort()), grant]) };
  let receipt = null;
  f.host.cut = (_, step) => { if (step === cuts[0]) throw Error('worker lost at ' + cuts.shift()); };
  f.host.native = () => ({ lookup: binding => { lookups.push(binding); return tag(binding, receipt); }, async submitOnce(binding, input) {
    submissions.push([binding, input]);
    started.resolve();
    await proceed.promise;
    receipt = { ...value };
    return tag(binding, receipt);
  } });
  await rejects(a.judge(), /worker lost at directory-sync/);
  const active = a.judge();
  await Promise.race([started.promise, active.then(() => { throw Error('judge did not dispatch'); })]);
  const b = await queueJudge(f, 'second', { model: sha('second model'), policy: sha('second policy') });
  const rotated = f.reopen({ cut: b.cut, history: new Map([[a.cut, roster]]) }), [claimed, queued] = f.row.judgments;
  deepEqual([f.rev, claimed, queued.proof.config, queued.claim], [4, { ...initial, claim: expected.digest }, b.cut, undefined]);
  equal(await b.judge(), undefined);
  proceed.resolve();
  await rejects(active, /worker lost at write/);
  f.host.beforeWrite = () => { receipt.complete = true; };
  const replay = a.bind({}, rotated), observed = await replay.judge(task.id, a.reply), before = f.bytes;
  deepEqual([observed, receipt.complete, lookups, submissions], [value, true, [expected, expected], [[expected, { reply: a.body, proof: a.evidence }]]]);
  deepEqual([await replay.judge(task.id, a.reply), f.bytes], [value, before]);
  for (const patch of [{ grant: 'rebound' }, { operation: 'act' }]) await denied(a.judge(patch, rotated));
  replay.revoke();
  await denied(replay.judge(task.id, a.reply));
  deepEqual(await b.judge(), { unavailable: true });
  deepEqual([f.rev, f.row.hold, f.row.judgments.map(entry => entry.outcome), lookups.length, submissions.length],
    [7, 'HOLD', [value, { unavailable: true }], 3, 1]);
});
test('judge timeout retains the worker slot and never accepts late evidence', async t => {
  const f = await enrolledFixture(), late = Promise.withResolvers(), signals = [];
  const a = await queueJudge(f, 'first'), b = await queueJudge(f, 'second'), c = await queueJudge(f, 'third');
  t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
  t.mock.method(performance, 'now', Date.now);
  f.host.native = () => ({ lookup(binding, abort) {
    if (signals.push(abort) === 1) { t.mock.timers.tick(1000); return late.promise.then(() => tag(binding, null)); }
    t.mock.timers.setTime(Date.now() + (signals.length === 2 ? 1000 : 1001));
    return tag(binding, { config: b.cut, ...b.manifest.judge, complete: true });
  } });
  deepEqual(await a.judge(), { unavailable: true });
  deepEqual([signals[0].aborted, await b.judge(), f.rev, signals.length], [true, undefined, 6, 1]);
  const before = f.bytes;
  late.resolve();
  deepEqual([await a.judge(), f.bytes, signals.length], [{ unavailable: true }, before, 1]);
  for (const [entry, revision, aborted] of [[b, 8, [true, false]], [c, 10, [true, false, false]]])
    deepEqual([await entry.judge(), f.rev, signals.map(signal => signal.aborted)],
      [{ unavailable: true }, revision, aborted]);
});
test('judge captures a synchronous receipt before provider microtask reuse', async t => {
  const f = await enrolledFixture(), a = await queueJudge(f, 'first');
  const verdict = { config: a.cut, ...a.manifest.judge, complete: true }, value = { ...verdict };
  const lookup = t.mock.fn(binding => { queueMicrotask(() => value.complete = false); return tag(binding, value); });
  const submitOnce = t.mock.fn(), cut = f.host.cut = t.mock.fn();
  f.host.native = () => ({ lookup, submitOnce });
  const reader = a.bind(), result = await reader.judge(task.id, a.reply), bytes = f.bytes, { revision, rows: [row] } = f.book;
  deepEqual([result, row.judgments[0].outcome, await reader.judge(task.id, a.reply)], [verdict, verdict, verdict]);
  deepEqual([revision, row.hold, f.bytes, value.complete, lookup.mock.callCount(), submitOnce.mock.callCount(),
    cut.mock.calls.map(call => call.arguments[1])], [4, 'HOLD', bytes, false, 1, 0, [...order, ...order]]);
});
const world = (journal, now, until = now) => {
  const seen = journal.filter(row => (row[5] ?? row[2]) <= until), open = new Map(seen.map(([id, kind, at]) => [id, kind === 'session_started' ? at : null]));
  return observe(now, [...open].map(([id, from]) => from === null ? { id, account_id: account, availability: 'stopped' } : running(id, from)), seen);
};
const pair = async (rate = 360) => {
  const first = { ...shadowTask, declaration: { ...shadowTask.declaration, rateReview: { id: 'bound', rate } } }, f = await enrolledFixture([first, otherTask]);
  await f.write(1, { ...approval, declaration: first.declaration });
  await f.write(2, { ...approval, parent: otherTask.id }, { task: otherTask.id });
  return f;
};
async function play(journal, steps, last, mask, { slots, rate, books } = {}) {
  const f = books ? await enrolledFixture(books, 1) : await pair(rate);
  let polls = 0, reason;
  const poll = async (now, sid, index, until) => {
    const input = world(journal, now, until), saved = f.bytes;
    if (slots) input.policy.slots = slots;
    const result = await f.check(input, sid && request(sid), { task: [task.id, otherTask.id][index] });
    if (result.spent === null) equal(f.bytes, saved);
    return result;
  };
  for (const step of steps) {
    const [now, sid, index = mask >> polls++ & 1, until] = [].concat(step);
    if (step === 'drop') await f.write(f.rev, { ...shadowTask, state: 'dropped' });
    else reason = (await poll(now, sid, index, until)).reason;
  }
  const spent = [];
  for (const index of books?.keys() ?? [0, 1]) spent.push((await poll(last, null, index)).spent);
  const saved = f.bytes;
  await poll(last, null, spent.length - 1);
  equal(f.bytes, saved);
  if (books) equal(f.book.rows.some(row => 'owned' in row.shadow), spent.includes(null));
  return [...spent, reason];
}
const [a1, a2] = [start('a', 110), stop('a', 120)];
const late = [a1, a2, [...start('a', 125), 'claude', 505], [...stop('a', 128), 'claude', 505]];
const claim = (at, after, remaining, extra) => ({ account, at, after, remaining, ...extra });
const book = (at, cursor, completed, owned, row = shadowTask, size = 100) => ({ ...row, declaration: { ...row.declaration, size },
  shadow: { at, cursor, completed, owned: { a: owned } } });
const clockRows = {
  'A-F1 restart spend is poll-invariant': {
    journal: [a1, a2, start('a', 130)], steps: [[100, 'a', 0], 125, 135, 150], last: 150, expected: [30, 0],
  },
  'C-F1 handoff keeps the former owner interval': {
    journal: [a1, stop('a', 200), start('a', 220)], steps: [[100, 'a', 0], 205, [210, 'a', 1], 225], last: 230, expected: [90, 10],
  },
  'B-F2 reused id never revives the former owner': {
    journal: [a1, stop('a', 130), start('a', 140)], steps: [[100, 'a', 0], 120, [135, 'a', 1], 145], last: 150, expected: [20, 10],
  },
  'D-F2 running incumbent holds the slot for any requester': {
    journal: [a1], steps: [[100, 'a', 0], 115, [120, 'b', 1]], last: 125, expected: [15, 0, 'reservation'], options: { slots: 1 },
  },
  'D-F2 pending grant holds its slot until the task ends': {
    journal: [], steps: [[100, 'a', 0], [120, 'b', 1], 'drop', [130, 'b', 1]], last: 140, expected: [0, 0, 'admit'], options: { slots: 1 },
  },
  'A-F2 mixed rates price each incumbent': {
    journal: [a1], steps: [[100, 'a', 0], [120, 'b', 1]], last: 125, expected: [15, 0, 'pacing'], options: { rate: 720.5 },
  },
  'RV-1 clock behind the last accepted check refuses': {
    journal: [a1], steps: [[100, 'a', 0], [150, null, 0], [140, null, 0]], last: 150, expected: [40, 0, noClock],
  },
  'a forward-stepped grant keeps every second and refuses its task after the clock steps back': {
    journal: late, steps: [[500, 'a', 0], [130, null, 0, 600]], last: 600, expected: [3, 0, noClock],
  },
  'a forward-stepped grant refuses only its sid, never a fresh one': {
    journal: late, steps: [[500, 'a', 0], [130, 'b', 1], [130, 'a', 1, 600]], last: 600, expected: [3, 0, 'reservation'],
  },
  'B-F1 a consistent replay is not charged twice': {
    journal: [a1, stop('a', 130)], steps: [], last: 150, expected: [20], options: { books: [book(135, 2, 20, claim(100, 0, 80, { released: true }))] },
  },
  'C-F2 a partial legacy history refuses': {
    journal: [a1], steps: [], last: 150, expected: [null], options: { books: [book(120, 5, 0, claim(100, 5, 100))] },
  },
  'D-F1 a seeded completed total above the replayed closed spend refuses': {
    journal: [a1, stop('a', 130)], steps: [], last: 150, expected: [null],
    options: { books: [book(135, 2, 50, claim(100, 0, 50, { released: true }))] },
  },
  'a lost total above the replayed spend refuses': {
    journal: [a1], steps: [], last: 150, expected: [null], options: { books: [book(135, 1, 0, claim(100, 0, 0))] },
  },
  'RV-2 a re-granted sid with open time above the lost interval refuses': {
    journal: [start('a', 10), stop('a', 70), start('a', 110), stop('a', 250)], steps: [], last: 300, expected: [null],
    options: { books: [book(200, 3, 60, claim(100, 2, 940), shadowTask, 1000)] },
  },
  'a transfer splits one running incarnation at the grant': {
    journal: [a1], steps: [], last: 250, expected: [90, 50],
    options: { books: [book(150, 1, 0, claim(100, 0, 90)), book(210, 1, 0, claim(200, 1, 100), otherTask)] },
  },
  'an account without boundaries refuses even a closed run': {
    journal: [a1, a2], steps: [], last: 150, expected: [null], options: { books: [book(135, 2, 0, claim(100, 0, 100, { account: codex }))] },
  },
};
test('admission clock rows hold under every poll order', { timeout: 60000 }, async () => {
  for (const [name, { journal, steps, last, expected, options }] of Object.entries(clockRows)) {
    for (let mask = 0; mask < 1 << steps.filter(step => typeof step === 'number').length; mask++) {
      deepEqual((await play(journal, steps, last, mask, options)).slice(0, expected.length), expected, name + ' ' + mask);
    }
  }
});
test('stale snapshots undercount by at most the freshness window', async () => {
  const f = await pair(), journal = [a1, a2, start('a', 135)], stale = (observed, now) => ({ ...world(journal, observed), now });
  await f.check(world(journal, 100), request('a'));
  const lagging = await f.check(stale(130, 160), null), late = await f.check(stale(129, 160), null);
  deepEqual([lagging.spent, late.reason], [10, noClock]);
});
test('the roster must agree with the open run, and each sid keeps event order', async () => {
  const f = await pair();
  await f.check(world([], 100), request('a'));
  const spent = async (journal, patch) => {
    const input = world(journal, 125);
    Object.assign(input.state.result.sessions[0], patch);
    return (await f.check(input, null)).spent;
  };
  deepEqual(await spent([a1], {}), 15);
  deepEqual(await spent([a1], { account_id: alternate }), null);
  deepEqual(await spent([a1], { active_since: 111 }), null);
  deepEqual(await spent([['a', 'turn_started', 115], a1], {}), null);
  deepEqual(await spent([a1, a2], {}), 10);
  deepEqual(await spent([a1, a2], { availability: 'running', active_since: 110 }), null);
  deepEqual(await spent([a1, a2], { availability: 'running', account_id: alternate }), null);
  const input = observe(125, [running('a', 110)], [a1, ['a', 'turn_started', 130]]);
  deepEqual((await f.check(input, null)).spent, null);
});
const peer = { ...lead, lead: 'peer', subject: 'peer' };
test('slots and sids are read from every registered owner book', async () => {
  const f = await pair(), shadow = { at: 90, grants: [{ id: 'z', account, at: 90, cut: { cursor: 0 } }], resets: {}, stop: null };
  await f.enroll([{ ...shadowTask, shadow }], 1, peer);
  const ask = async (id, slots) => (await f.check(Object.assign(world([], 100), slots && { policy: { ...world([], 100).policy, slots } }), request(id))).reason;
  deepEqual([await ask('z'), await ask('b', 1), await ask('b')], ['reservation', 'reservation', 'admit']);
});
test('an unimported peer, an unregistered book file or a corrupt peer book refuses the clock', async () => {
  const f = await pair(), reason = async () => (await f.check(world([], 100), request('b'))).reason;
  f.offline([], 0, peer);
  f.host.owners.set(ownerKey(peer), { ...f.host.owners.get(ownerKey(peer)), offlineImport: () => ({ revision: 0, rows: [] }) });
  deepEqual(await reason(), noClock);
  await f.enroll([], 0, peer);
  deepEqual(await reason(), 'admit');
  writeFileSync(f.bookPath(peer), '{');
  deepEqual(await reason(), noClock);
  writeFileSync(f.bookPath(peer), JSON.stringify({ owner: [peer.project, peer.lead], revision: 0, rows: [] }));
  writeFileSync(f.host.root + '/book-' + '0'.repeat(64) + '.json', '{}');
  deepEqual(await reason(), noClock);
});
