import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import childProcess from 'node:child_process';
import { createHash } from 'node:crypto';
import fs, { lstatSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { tmpdir } from 'node:os';
import { setTimeout as delay } from 'node:timers/promises';
import { after, test } from 'node:test';
import { helm, landingEvidence } from '../src/helm.mjs';
const task = { id: 'task:1', kind: 'task', state: 'declared', owner: 'agent', declaration: { scope: 'proof' } };
const question = { id: 'question:1', kind: 'question', state: 'open', opened: 0, default: 'continue' };
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const sha = value => hash(JSON.stringify(value));
const cases = {
  'record revision, frozen declaration and question expiry': async ({ f, read }) => {
    await rejects(f.write(0, { ...task, hold: 'stale' }), /revision conflict/);
    await rejects(f.write(1, { ...task, declaration: { scope: 'changed' } }), /invalid task declaration/);
    for (const id of ['x', 'question:1 x', 'question:' + 'a'.repeat(120), 'promise:1']) await rejects(f.write(1, { ...question, id }), /invalid record identity/);
    for (const deadline of ['tomorrow', Infinity, NaN, 1800001])
      await rejects(f.write(1, { ...question, deadline }), deadline === 1800001 ? /needs a reason/ : /finite timestamp/);
    const writer = f.bind({ approval: sha([1, question]) }); f.host.beforeWrite = writer.revoke;
    await rejects(writer.write(1, question), /scope unavailable/); f.host.beforeWrite = undefined;
    await f.write(1, question);
    for (const [action, at, now] of [['question:2', 1800000, 1800000], [question.id, Infinity, Infinity], [question.id, 1, 1800000]])
      await rejects(f.bind({ action, now: at }).expire(question.id, now), /scope unavailable/);
    for (const [now, revision] of [[1799999, undefined], [1800000, 3]])
      equal(await f.bind({ action: question.id, now }).expire(question.id, now), revision);
    deepEqual(read().rows.map((row, index) => index ? [row.state, row.resolution] : row), [{ ...task, revision: 1 }, ['expired', 'continue']]);
    await rejects(f.write(3, { ...task, state: 'reviewed' }), /scope unavailable/);
    await f.write(3, { ...task, state: 'ready' }); await f.write(4, { ...approval, declaration: task.declaration, result: 'r' }); equal(read().rows[0].state, 'reviewed');
  },
  'frozen action input and concurrent retry': async ({ f, act, intent, native }) => {
    const input = { kind: 'work', settings: { enabled: true } }, approved = structuredClone(input);
    f.host.beforeWrite = () => queueMicrotask(() => input.settings.enabled = false);
    for (const candidate of [input, approved]) equal(await act(candidate), undefined);
    await rejects(act(input), /action input changed/);
    native.lookup = async () => native.receipt ?? null;
    native.effect = async input => {
      input.settings.enabled = false;
      return native.receipt = await delay(30, 'done');
    };
    const receipts = await Promise.all([act(approved), act(approved)]), saved = intent();
    deepEqual([saved.input, saved.receipt, native.runs, receipts], [approved, 'done', 2, ['done', 'done']]);
  },
  'retry recovers from the authoritative store after cache loss': async ({ f, act, intent, native, read, t }) => {
    equal(await act(), undefined);
    await faulted(t, 'rmSync', path => fs.symlinkSync(f.path, path), () => rejects(f.write(2, question), { code: 'EEXIST' }));
    await f.write(2, question);
    native.lookup = async () => 'recovered';
    equal(await act({ kind: 'work' }), 'recovered');
    deepEqual([intent().receipt, native.runs, read().rows[1].id], ['recovered', 1, question.id]);
  },
  'whole-reply capture, scoped references, HOLD and a protected operator hold': async ({ f, act, candidates, read }) => {
    await f.write(1, { id: 'promise:1', kind: 'promise', state: 'open' });
    const operator = f.bind({ role: 'operator', subject: 'operator' });
    for (const [actor, verb] of [[{ role: 'operator', subject: '' }, 'hold'], [{ subject: 'other' }, 'read'], [{ role: 'worker' }, 'read']])
      await rejects(f.bind(actor)[verb](...(verb === 'hold' ? [read().revision, 'protected'] : [task.id])), /scope unavailable/);
    for (const [index, hold] of Array(2).fill(['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.', 'Operator HOLD: do not deploy.']).flat().entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      const before = read().revision, held = index < 4 ? ['HOLD'] : ['protected', 'operator'];
      equal(await f.write(before, task), before + 1);
      if (index === 4) equal(await operator.hold(before + 1, 'protected'), before + 2);
      deepEqual([read().rows[0].hold, (await f.bind().read(task.id)).holder], index < 4 ? [undefined, undefined] : held);
      deepEqual(await f.stop(String(index), reply), { resolved: ['promise:1'], hold: held[0], correction: 'Record a disposition for captured candidates.' });
      const captured = read();
      equal((await f.stop(String(index), reply)).correction, null);
      deepEqual(read(), captured);
      deepEqual(candidates().slice(index * 8).map(row => [row.state, row.span]), [['resolved', reply], ...Array(7).fill(['unresolved', reply])]);
      await rejects(act(), /work held/);
    }
    const { revision } = read();
    for (const actor of [{}, { role: 'operator', subject: 'other' }]) await rejects(f.bind(actor).release(revision), /scope unavailable/);
    deepEqual([await operator.release(revision), read().rows[0].hold], [revision + 1, undefined]);
  },
};
const [account, alternate, codex] = ['claude:work', 'claude:personal', 'codex:work'];
const accounts = Object.fromEntries([account, alternate, codex].map(id => [id, ['seven_day']]));
const shadowTask = { ...task, state: 'running', declaration: { ...task.declaration, sha: 'source', tree: 'candidate', target: 'base',
  checks: ['unit'], accounts, size: 100, rateReview: { id: 'bound', rate: 360 } } };
const approval = { id: 'decision:approval', kind: 'decision', parent: task.id, state: 'approved', declaration: shadowTask.declaration };
const source = { approval: approval.id, target: 'base', hull: { verdict: 'pass', base: { tree: 'base' }, candidate: { tree: 'candidate' } },
  gate: { sha: 'source', passed: ['unit'] } };
const running = (id, active_since, account_id = account, activity = 'busy') => ({ id, account_id, active_since, activity, availability: 'running',
  live_activity: { state: activity === 'idle' ? 'turn_ended' : 'working' } });
const stopped = [{ id: 'a', account_id: account, availability: 'stopped' }];
const start = (id, at) => [id, 'session_started', at, { source: 'startup' }];
const end = at => ['a', 'session_ended', at, { reason: 'prompt_input_exit' }];
const history = [start('a', 110)];
const runA = [running('a', 110)];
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
const reserve = [observe(100), request(), { reason: 'admit', underuse: true }];
const traces = {
  'fresh window admits and underuse advises': [reserve],
  'stale, null, future and inconsistent windows refuse': [{ observed_at: 79 }, null, { observed_at: 201 }, { cycle_started_at: 201 }, { cycle: null },
    { fresh: false }, { resets_at: 200 }, { used_percent: 101 }, { cycle_started_at: null }, { resets_at: '1000' }]
    .map(patch => [observe(200, [], [], { patch }), request(), { reason: 'unknown-window' }]),
  'reservation and running identity count once': [reserve,
    [{ ...observe(110, runA, history), running: [{ id: 'a', account_id: account, remaining: 100 }] }, request('b'), { reason: 'admit' }]],
  'reset requires recorded time, exhausted weekly window and stored reset': [
    [observe(100, [], [], { used: 100 }), request(), { reason: 'exhausted' }],
    [reset(100, 100), request(), { reason: 'exhausted' }],
    ...[reset(101, 0), reset(101, 100, 0)].map(input => [input, request(), { reason: 'reset-ineligible' }]),
    ...['reset-due', 'reset-unconfirmed'].map(reason => [reset(101, 100), request(), { reason }]),
    ...[{ at: 100 }, { account_id: alternate }, { outcome: 'no' }, { cycle: 'other' }, { cycle: 'week' }, {}].map((bad, i) => [{ ...observe(102, [], [], { plan: 101,
      patch: { cycle: i === 4 ? 'week' : 'week2' } }), resetReceipts: { [account]: { at: 101, account_id: account, outcome: 'reset', cycle: 'week2', ...bad } } },
      request(), { reason: i < 5 ? 'reset-unconfirmed' : 'plan-missed' }]), [reset(102, 0), request(), { reason: 'plan-missed' }]],
  'usage below the pace baseline is unknown policy': [[observe(100, [], [], { used: 50, patch: { used_percent: 10 } }), request(), { reason: 'unknown-policy' }]],
  'missed plan does not redeem': [[reset(102, 100), request(), { reason: 'plan-missed' }]],
  'accounts without boundaries hold transfers with unknown time': [
    [observe(110, [running('a', 100, codex)], [['a', 'turn_started', 100, {}, 'codex']]), request('a', codex), { reason: 'unknown-clock', spent: null }]],
  'account switch retains prior runtime': [reserve,
    [observe(141, stopped, [...history, end(140)]), request('a', alternate), { reason: 'admit' }],
    [observe(160, [running('a', 150, alternate)], [...history, end(140), start('a', 150)]), null, { spent: 40 }]],
  'concurrent runtime sums and compaction keeps counting': [reserve,
    [observe(100), request('b'), { reason: 'admit' }],
    [observe(100), request('c'), { reason: 'pacing' }],
    [observe(150, [...runA, running('b', 120)], [...history, start('b', 120), ['a', 'compacted', 125], ['a', 'session_started', 125, { source: 'compact' }]]), null, { spent: 70 }]],
  'event gap and backward time hold work': [reserve,
    ...[observe(101, [], [], { gap: true }), observe(99)].map(input => [input, request('b'), { reason: 'unknown-clock' }])],
  'twice-size stop persists after restart and retains reservation until confirmed': [reserve,
    [observe(210, runA, history), null, { atSize: true }],
    [observe(310, runA, history), null, { stop: 'twice-size', 'owned.a.released': undefined }],
    [observe(311, stopped, history), null, { reason: 'unknown-clock', spent: null, stop: 'twice-size', 'owned.a.released': undefined }],
    [observe(312, stopped, [...history, end(310)]), null, { stop: 'twice-size', 'owned.a.released': true }]],
  'paused and quota-wait do not stall': [reserve,
    ['paused'], [idle(140), null, { incidents: [] }],
    ['running'], [idle(141, 100), null, { incidents: [], stop: 'exhausted' }]],
  'active turn is not a stall': [reserve,
    [observe(140, runA, [...history, ['a', 'turn_completed', 115], ['a', 'turn_started', 116]]), null, { incidents: [] }]],
  'one incident per stall': [reserve, [idle(139), null, { incidents: [] }], ...[140, 141].map(now => [idle(now), null, { incidents: [['stall', 120]] }])],
};
for (const [name, trace] of Object.entries(traces)) cases[name] = async ({ f, read, candidates }) => {
  await f.write(1, approval);
  for (const [input, request, expected] of trace) {
    if (typeof input === 'string') {
      await f.write(read().revision, { ...shadowTask, state: input });
      continue;
    }
    const actual = { ...await f.check(input, request), incidents: candidates().map(row => [row.reason, row.at]) };
    for (const [key, value] of Object.entries(expected)) deepEqual(key.split('.').reduce((node, part) => node[part], actual), value, key);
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
const moved = git('commit-tree', previous + '^{tree}', '-p', previous, '-m', 'target moved');
const refreshed = git('commit-tree', 'HEAD^{tree}', '-p', moved, '-p', result, '-m', 'rebuilt merge');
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
const lifecycle = {
  'exact Hull and check receipts land': [[{}, result, 1, 'landed']],
  'moved target requires fresh approval and conditional update': [
    [{ at: moved }], [{ fresh: true, race: previous }, 'refused', 1],
    [{ at: moved, fresh: true, action: 'fresh' }, refreshed, 2, 'landed']],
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
    [{ lost: true }, null, 1], [{ action: 'second' }, null, 1], [{}, null, 1],
    [{ recover: true, observed: previous }, null, 1], [{ recover: true }, result, 1, 'landed']],
  'no-code close requires reviewed artifact hash': [undefined, hull.checker, artifact]
    .map(hash => [{ input: { kind: 'close', artifact: hash } }, ...(hash === artifact ? [artifact, 0, 'closed'] : [])]),
  'unknown retirement stop keeps files': [[{ input: { kind: 'retire' }, stop: 'unknown' }]],
  'retirement requires reachable commits and preserved work': [
    [{ input: { kind: 'retire' }, reachable: false }], [{ input: { kind: 'retire' }, work: 'dirty' }],
    [{ input: { kind: 'retire' }, work: 'saved' }, 'cleaned', 2]],
  'execution-time stop becomes unknown after intent': [[{ input: { kind: 'retire' }, loseStop: true }]],
  'execution-time owner changes before second removal': [[{ input: { kind: 'retire' }, transfer: true }, 'refused', 1]],
};
for (const [name, trace] of Object.entries(lifecycle)) cases[name] = async ({ f, act, intent, native, read, t }) => {
  const [[first]] = trace;
  if (first.moveHead) {
    const run = t.mock.method(childProcess, 'execFileSync', (bin, ...args) => {
      const stdout = execFileSync(bin, ...args);
      if (bin === process.execPath) git('update-ref', 'HEAD', previous, result);
      return stdout;
    });
    syncBuiltinESMExports();
    t.after(() => run.mock.restore());
    t.after(syncBuiltinESMExports);
    t.after(() => git('update-ref', 'HEAD', result));
  }
  const declaration = first.input?.kind === 'close' ? task.declaration : { ...landing, ...first.declaration };
  const review = { ...approval, declaration, expected: previous, result: first.result ?? result, parent: first.parent ?? task.id, artifact };
  await f.enroll([{ ...task, state: 'reviewed', declaration }, ...(first.parent ? [{ ...task, id: first.parent, declaration }] : []), review], 2);
  await rejects(f.write(2, { ...read().rows[0], state: 'landed' }), /requires an action receipt/);
  const files = { owned: task.owner, next: task.owner, foreign: 'other', sibling: task.owner };
  let target = previous;
  for (const [step, receipt = 'refused', effects = 0, state = 'reviewed'] of trace) {
    target = step.at ?? target;
    const stop = () => step.loseStop && read().rows[0].actions?.length ? undefined : step.stop ?? 'confirmed';
    if (step.fresh) {
      const revision = read().revision;
      equal(await f.write(revision, { ...review, expected: target, result: refreshed }), revision + 1);
    }
    native.gate = sha => ({ sha: step.gateSha ?? sha, passed: ['unit'] });
    native.target = () => step.observed ?? target;
    native.lookup = () => step.recover ? result : undefined;
    native.preservation = async () => ({ task: task.id, owner: task.owner, stop: stop(), reachable: step.reachable ?? true,
      work: step.work ?? 'clean', resources: Object.entries(files).map(([id, owner]) => ({ id, owner, task: id === 'sibling' ? 'task:2' : task.id })) });
    native.remove = async (_, resource) => {
      equal(intent().plan.kind, 'retire');
      native.runs++;
      if (stop() !== 'confirmed' || files[resource.id] !== resource.owner || resource.id === 'sibling') return false;
      if (step.transfer) files.next = 'other';
      return delete files[resource.id];
    };
    native.effect = async effect => {
      target = step.race ?? target;
      if (target !== effect.expected) return 'refused';
      target = effect.result;
      return step.lost ? undefined : target;
    };
    equal(await act({ kind: 'land', review: review.id, ...step.input }, step.action), receipt ?? undefined);
    if (receipt === null) equal(read().rows[0].actions[0].receipt, undefined);
    const owned = receipt === 'cleaned' ? [] : step.transfer ? ['next'] : ['owned', 'next'];
    deepEqual([read().rows[0].state, native.runs, Object.keys(files)], [state, effects, [...owned, 'foreign', 'sibling']]);
  }
};
test('vendored Hull matches the pinned upstream bytes', () => equal(hash(readFileSync(checker)), '7351b57b9d4aebcc43e45dc16f0c0a9e012a51fa16c94b3a48dc2bc060402449'));
const roster = sha('offline roster');
const put = (path, value) => writeFileSync(path, JSON.stringify(value));
const identity = path => { const { dev, ino } = lstatSync(path); return [dev, ino]; };
const ownerKey = actor => JSON.stringify([actor.project, actor.lead]);
const lead = { project: 'project', lead: 'lead', worker: task.owner, task: task.id, role: 'lead', subject: 'lead' };
const tag = ({ key, digest, grant }, value) => ({ key, digest, grant, value });
const faulted = async (t, method, fault, run) => { t.mock.method(fs, method, fault, { times: 1 }); syncBuiltinESMExports();
  try { return await run(); } finally { t.mock.restoreAll(); syncBuiltinESMExports(); } };
const resultHold = { resolved: [], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' };
function fixture(initial = [task]) {
  const root = mkdtempSync(repo + '/state-'), lock = root + '/helm.lock', leases = new Map(), owners = new Map();
  writeFileSync(lock, '');
  const host = { root, identity: identity(root), lock: identity(lock), owners,
    authenticate: token => leases.get(token), permits: () => true };
  const archive = (policy = observe(100).policy, judge = { model: sha('model'), policy: sha('rules') }) => {
    const manifest = { roster, policy, judge }, cut = sha(manifest), file = root + '/bootstrap-' + cut;
    put(file, manifest);
    return { manifest, cut, file };
  };
  const bookPath = actor => root + '/book-' + hash(ownerKey(actor)) + '.json';
  const path = bookPath(lead), bytes = () => readFileSync(path, 'utf8'), read = (file = path) => JSON.parse(readFileSync(file));
  const bind = (patch = {}, opener = host) => {
    const token = Symbol();
    leases.set(token, { ...lead, ...patch });
    return { ...helm(opener, token), revoke: () => leases.delete(token) };
  };
  const reopen = (key, patch) => ({ ...host, owners: new Map(owners).set(key, { ...owners.get(key), ...patch }) });
  const offline = (rows = initial, revision = 1, actor = lead, binding = row =>
    ({ ...actor, task: row.parent ?? (row.kind === 'task' ? row.id : actor.task), approver: actor.subject }), patch) => {
    const key = ownerKey(actor), cwd = actor.cwd ?? repo;
    const tasks = new Map(rows.filter(row => row.kind === 'task').map(row => [row.id, { worker: row.owner, protocol: 'v1' }]));
    tasks.set(actor.task, { worker: actor.worker, protocol: 'v1' });
    owners.set(key, { cwd, aliases: new Map([[cwd, identity(cwd)]]), tasks, roster, cut: archive().cut });
    const offlineImport = () => ({ revision, rows: rows.map(row => row.revision === undefined ? { ...row, revision } : row) });
    return reopen(key, { offlineImport, binding, ...patch });
  };
  const enroll = (rows, revision, actor = lead, binding) => bind(actor, offline(rows, revision, actor, binding)).read(actor.task);
  const write = (expected, row, patch) => bind({ approval: sha([expected, row]), ...patch }).write(expected, row);
  const act = (input = { kind: 'work' }, action = 'action', patch, opener) => bind({ action, operation: input.kind,
    turn: 'turn', grant: action, ...patch }, opener).act(patch?.task ?? lead.task, action, input);
  const stop = (reply, body, patch, opener) => bind({ role: 'hook', subject: lead.worker, protocol: 'v1',
    enrollment: 'legacy', turn: 'turn', reply: [reply, sha(body)], ...patch }, opener).stop(lead.task, reply, body);
  const check = (input, request, patch = {}) => bind({ observation: sha(request ?? null), ...patch }, {
    ...reopen(ownerKey({ ...lead, ...patch }), { cut: archive(input.policy).cut }), observe: () => input,
  }).check(patch.task ?? lead.task, request);
  return { host, archive, enroll, offline, reopen, read, bytes, path, bookPath, bind, write, act, stop, check };
}
const enrolledFixture = async (rows, revision) => { const f = fixture(rows); await f.enroll(rows, revision); return f; };
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  const f = fixture([Object.hasOwn(traces, name) ? shadowTask : task]);
  const read = ({ rows, ...book } = f.read()) => ({ ...book, rows: rows.map(({ approver, ...row }) => row) });
  const intent = (id = 'action') => f.read().rows[0].actions.find(action => action.id === id);
  const native = { runs: 0, lookup: () => undefined, async run(id, input) {
    const saved = intent(id);
    deepEqual([input, saved.digest], [saved.plan ?? saved.input, sha(saved.input)]);
    native.runs++;
    return native.effect?.(input);
  } };
  f.host.native = () => Object.fromEntries(['run', 'lookup', 'target', 'gate', 'preservation', 'remove'].map(method =>
    [method, async (binding, ...args) => tag(binding, await native[method](
      ...(['run', 'lookup', 'remove'].includes(method) ? [binding.key[4]] : []), ...args))]));
  if (!Object.hasOwn(lifecycle, name)) await f.enroll();
  await prove({ f, act: f.act, candidates: () => read().rows.filter(row => row.kind === 'incident'), read, intent, native, t });
});
const otherTask = { ...shadowTask, id: 'task:other' };
test('same-task approval required to admit', async t => {
  const foreign = { ...approval, parent: otherTask.id };
  const original = await enrolledFixture([shadowTask, otherTask]), f = fixture([shadowTask, otherTask]);
  deepEqual([await original.write(1, foreign).catch(error => error.message), await original.write(1, foreign, { task: otherTask.id })], ['scope unavailable', 2]);
  const certified = original.read();
  await f.enroll(certified.rows, certified.revision);
  deepEqual(f.read(), certified);
  const b = f.bind({ task: otherTask.id }), signed = { ...foreign, revision: 2, approver: lead.subject };
  deepEqual([await b.read(approval.id), await f.bind().read(approval.id)], [signed, undefined]);
  const native = f.host.native = t.mock.fn();
  const result = await f.check(observe(100), request());
  deepEqual([result.reason, result.owned, native.mock.callCount()], ['scope', {}, 0]);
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
  const first = f.bind({ action, operation: input.kind, turn: 'turn', grant: action }), before = f.read().revision;
  equal(await first.write(before, question), before + 1);
  equal(await a(input, action), undefined);
  await rejects(a(input, action, { ...b, ...replay }), /scope unavailable/);
  const other = { ...lead, ...b }, otherPath = f.bookPath(other);
  await f.enroll([], 0, other);
  equal(await f.bind(other).read(question.id), undefined);
  await f.write(0, { ...shadowTask, owner: other.worker }, other);
  const saved = f.bytes();
  for (const [row, patch] of [[{ ...question, parent: otherTask.id }, worker], [{ ...approval, parent: otherTask.id }], [task, worker], [{ ...task, id: 'task:2' }],
    [{ ...task, owner: 'other' }], [{ ...task, parent: task.id }], [{ ...question, owner: 'other' }]]) await rejects(f.write(f.read().revision, row, patch), /scope unavailable/);
  for (const [row, patch] of [[{ ...approval, declaration: task.declaration }, worker], [approval], [{ ...approval, declaration: task.declaration }, { approval: 'x' }],
    [question, { role: 'reviewer' }]]) await rejects(f.write(f.read().revision, row, patch), /bound signer/);
  await rejects(a({ kind: 'retire' }, 'retire', worker), /scope unavailable/);
  await f.check(observe(100), null, { ...b, role: 'scheduler' });
  for (const patch of [{ role: 'scheduler' }, { observation: 'x' }]) await rejects(f.check(observe(100), request(), patch), /scope unavailable/);
  await rejects(f.bind({ observation: sha(null) }, { ...f.host, observe: () => observe(100) }).check(question.id, null), /scope unavailable/);
  const foreignBook = f.read(otherPath), registered = f.host.owners.get(ownerKey(lead));
  for (const cwd of ['linked-a', 'linked-b'].map(name => repo + '/' + name)) {
    git('worktree', 'add', '-q', '--detach', cwd);
    equal(git('-C', cwd, 'rev-parse', '--path-format=absolute', '--git-common-dir'), repo + '/.git');
    registered.aliases.set(cwd, identity(cwd));
    deepEqual(await f.bind({ cwd }).read(question.id), f.read().rows.find(row => row.id === question.id));
    await rejects(f.check(observe(100), null, { ...b, cwd, role: 'scheduler' }), /scope unavailable/);
  }
  const duplicate = new Map(f.host.owners).set(ownerKey({ ...lead, ...project }), registered);
  throws(() => f.bind({}, { ...f.host, owners: duplicate }), /ambiguous project registration/);
  deepEqual([runs.length, lookups.length, f.bytes(), f.read(otherPath)], [1, 0, saved, foreignBook]);
  equal(await a(input, action, b), 'other receipt');
  await f.enroll([task], 1, { ...lead, ...project });
  equal(await a(input, action, project), 'other receipt');
  deepEqual(runs.map(run => run.key), [lead, other, { ...lead, ...project }].map(actor =>
    [actor.project, actor.lead, task.id, 'act', action]));
  for (lookup of [() => tag(runs[1], 'foreign receipt'), binding => tag({ ...binding, key: [...binding.key, 'step'] }, 'wrong step')])
    equal(await a(input, action), undefined);
  lookup = binding => tag(binding, null);
  f.host.permits = () => false;
  await rejects(a(input, action), /scope unavailable/);
  lookup = binding => tag(binding, 'scoped receipt');
  equal(await a(input, action, replay), 'scoped receipt');
  const settled = f.bytes(), counts = [runs.length, lookups.length];
  for (const patch of [{ ...replay, issuer: 'other' }, { turn: 'other' }, { operation: 'land' }, { grant: 'other' },
    { legacy: 'old' }, worker, { ...b, ...replay }, { task: otherTask.id }, { cwd: '/' }, { action: 'other' }])
    await rejects(a(input, action, patch), /scope unavailable/);
  equal(await a(input, action, replay), 'scoped receipt');
  first.revoke();
  for (const retry of [() => first.read(question.id), () => first.act(task.id, action, input)]) await rejects(retry, /scope unavailable/);
  deepEqual([f.read().revision, f.read(otherPath).revision, runs.length, lookups.length, f.bytes()], [4, 4, ...counts, settled]);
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
  const before = f.bytes(), lookups = [];
  f.host.native = () => ({ lookup: binding => { lookups.push(binding); return tag(binding, 'recovered'); } });
  for (const legacy of [undefined, 'rebound']) await rejects(f.act(input, 'old', { legacy }), /scope unavailable/);
  deepEqual([lookups, f.bytes()], [[], before]);
  equal(await f.act(input, 'old', { legacy: grant.at(-1) }), 'recovered');
  deepEqual([lookups[0].grant, f.read().revision], [grant, 9]);
  const held = await enrolledFixture([{ ...task, actions: [old] }], 8);
  held.host.native = () => { throw Error('unknown old namespace reached native'); };
  equal(await held.act(input, 'old'), undefined);
  deepEqual(held.read().rows[0].actions, [{ ...old, grant: null }]);
});
const cached = { ...resultHold, correction: null }, order = ['write', 'file-sync', 'rename', 'directory-sync'];
const cuts = [['write', false], ['file-sync', false], ['rename', false], ['rename', true], ['directory-sync', true], ['failed-sync', true]];
async function recovery(t, f, run, { old, next, result, replay = result }) {
  const restore = () => old === undefined ? rmSync(f.path, { force: true }) : writeFileSync(f.path, old);
  const read = () => fs.existsSync(f.path) ? f.bytes() : undefined;
  for (const [phase, survives] of cuts) {
    restore();
    const calls = [], syncFails = phase === 'failed-sync';
    f.host.cut = (file, step) => {
      equal(file, f.path);
      calls.push(step);
      if (syncFails && step === 'rename') {
        t.mock.method(fs, 'fsyncSync', fd => { equal(fs.fstatSync(fd).isDirectory(), true); throw Error('fsync failed'); }, { times: 1 });
        syncBuiltinESMExports();
      }
      if (step === phase) throw Error('writer lost');
    };
    try { await rejects(run(), syncFails ? /fsync failed/ : /writer lost/); }
    finally { t.mock.restoreAll(); syncBuiltinESMExports(); }
    const steps = order.slice(0, order.indexOf(syncFails ? 'rename' : phase) + 1);
    deepEqual([calls, read()], [steps, steps.includes('rename') ? next : old]);
    if (phase === 'rename' && !survives) restore();
    equal(read(), survives ? next : old);
    let commits = 0;
    f.host.cut = (_, step) => { if (step === 'directory-sync') commits++; };
    deepEqual([await run(), await run()], [survives ? replay : result, replay]);
    deepEqual([read(), commits], [next, Number(!survives)]);
  }
}
function checkedStop(f, row, reply = 'reply', judge, turn = 'first') {
  const { cut, manifest, file } = f.archive(undefined, judge), body = 'HOLD until review.';
  const evidence = { project: lead.project, lead: lead.lead, task: task.id, reply, issuer: lead.worker,
    config: cut, ...manifest.judge, turn, digest: sha(body),
    records: [[task.id, row.revision, sha(row)]], receipts: ['a', 'b', 'c'].map(sha) };
  const stop = (text = body, patch, opener) => f.stop(reply, text,
    { enrollment: 'shadow', grant: evidence.turn, turn: evidence.turn, cut, roster, ...patch }, opener);
  return { cut, manifest, file, reply, body, evidence, stop };
}
for (const mixed of [false, true]) test(mixed ? 'mixed archived configurations hold the exact parent book and both Stop retries' :
  'exact parent Stop and charges survive interrupted owner import', async t => {
  const shadow = { at: 100, cursor: 0, completed: 0, owned: { legacy: { account, after: 0, at: 99, remaining: 100 } } };
  let legacy = { revision: 1, rows: [{ ...shadowTask, shadow, revision: 1 }] }, delivery;
  const f = fixture(), replies = mixed ? ['first', 'second'].map(reply =>
    checkedStop(f, legacy.rows[0], reply, { model: sha(reply), policy: sha('rules') })) : [checkedStop(f, legacy.rows[0])];
  const [{ body, stop, evidence: { turn: grant } }] = replies;
  const { helm: previous } = await import('data:text/javascript,' + encodeURIComponent(git('show', '2e2ca964a112cf3681ce4837af85576ed3b94627:src/helm.mjs')));
  const prior = previous({ read: () => legacy, write: (_, book) => { legacy = book; } }, f.path + '.parent', { checkedReply: () => delivery.evidence });
  for (const expected of [resultHold, cached]) for (delivery of replies)
    deepEqual(await prior.stop(task.id, delivery.reply, body), expected);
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
    await rejects(stop(body, { grant: 'rebound' }, source), /scope unavailable/);
  } else {
    const imported = { ...row, judgments: [{ ...judgment, grant }] }, next = { owner: [lead.project, lead.lead], revision: 2, rows: [imported, capture] };
    await recovery(t, f, () => enroll(true), { next: JSON.stringify(next), result: imported });
    deepEqual([await f.bind().read(task.id), await stop(), await stop()], [imported, cached, cached]);
    await rejects(stop(body, { grant: 'rebound' }), /scope unavailable/);
    equal(f.bytes(), JSON.stringify(next));
    rmSync(f.path);
    await rejects(enroll(false), /unverified legacy judgment/);
  }
  throws(f.read, { code: 'ENOENT' });
});
test('shadow Stop commits checked capture and intent once', async t => {
  const f = await enrolledFixture();
  const old = f.bytes(), { body, reply, cut, manifest, file, evidence, stop } = checkedStop(f, f.read().rows[0]);
  let commits = 0;
  await rejects(stop(), /unbound shadow reply/);
  equal(f.bytes(), old);
  f.host.checkedReply = actor => ({ ...evidence, turn: actor.turn, digest: actor.reply[1] });
  await rejects(stop(body, { cut: undefined }), /unbound bootstrap/);
  await rejects(stop(body, { protocol: 'other' }), /unbound shadow reply/);
  deepEqual(await stop(), resultHold);
  const next = f.bytes(), { revision: capturedRevision, rows: [held, capture] } = f.read();
  const key = turn => [lead.project, lead.lead, task.id, 'judge', turn, reply];
  const intent = { key: key(evidence.turn), grant: evidence.turn, digest: sha(body), proof: structuredClone(evidence), reply: body, result: resultHold };
  deepEqual(held, { ...JSON.parse(old).rows[0], revision: 2, hold: 'HOLD', judgments: [intent] });
  deepEqual([capturedRevision, capture.revision, capture.kind, capture.state, capture.index, capture.span], [2, 2, 'incident', 'unresolved', 0, body]);
  await recovery(t, f, stop, { old, next, result: resultHold, replay: cached });
  f.host.cut = (_, step) => { if (step === 'directory-sync') commits++; };
  await faulted(t, 'fsyncSync', () => { throw Error('observer sync failed'); }, () => rejects(stop(), /observer sync failed/));
  await rejects(stop('Changed'), /reply changed/);
  await rejects(stop(body, { grant: 'other' }), /scope unavailable/);
  for (const [record, field, message] of [...Object.keys(evidence.receipts).map(index => [evidence.receipts, index, /evidence changed/]),
    ...['config', 'model', 'policy', 'issuer'].map(field => [evidence, field, /unbound shadow reply/])]) {
    const original = record[field]; record[field] = sha('rebound'); await rejects(stop(), message); record[field] = original; }
  put(file, { ...manifest, judge: { ...manifest.judge, model: sha('replacement') } });
  await rejects(stop(), /bootstrap digest changed/);
  put(file, manifest);
  const replacement = f.archive(manifest.policy, { ...manifest.judge, model: sha('new model') });
  await rejects(stop(body, { cut: replacement.cut }), /unbound bootstrap/);
  const reopened = f.reopen(ownerKey(lead), { cut: replacement.cut, history: new Map([[cut, roster]]) });
  deepEqual([await stop(body, {}, reopened), commits, f.bytes()], [cached, 0, next]);
  Object.assign(evidence, replacement.manifest.judge, { config: replacement.cut });
  await rejects(stop(body, { cut: replacement.cut }, reopened), /judge binding changed/);
  evidence.turn = 'second';
  deepEqual(await stop(body, { cut: replacement.cut }, reopened), resultHold);
  const { revision, rows } = f.read(), judgments = rows[0].judgments;
  deepEqual([commits, revision, rows.filter(row => row.kind === 'incident').length, judgments.length], [1, 3, 2, 2]);
  deepEqual([judgments[0], judgments[1].key], [intent, key('second')]);
});
async function queueJudge(f, turn, judge) {
  const x = checkedStop(f, f.read().rows[0], 'reply', judge, turn), host = f.reopen(ownerKey(lead), { cut: x.cut });
  deepEqual(await x.stop(undefined, {}, { ...host, cut: undefined, checkedReply: () => x.evidence }), resultHold);
  return { ...x, bind: (patch, opener = host) => f.bind({ role: 'replay', subject: 'scheduler', issuer: lead.worker, operation: 'judge',
    cut: x.cut, roster, turn, grant: turn, reply: [x.reply, sha(x.body)], ...patch }, { ...f.host, owners: opener.owners }) };
}
test('judge claims off-lock, recovers both interruptions and settles the archived cut once', { timeout: 5000 }, async () => {
  const f = await enrolledFixture(), started = Promise.withResolvers(), proceed = Promise.withResolvers();
  const a = await queueJudge(f, 'first'), value = { config: a.cut, ...a.manifest.judge, complete: false };
  const [initial] = f.read().rows[0].judgments, { key, grant } = initial, lookups = [], submissions = [], cuts = ['directory-sync', 'write'];
  const expected = { key, grant, digest: sha([key, a.body, Object.fromEntries(Object.entries(a.evidence).sort()), grant]) };
  let receipt = null;
  f.host.cut = (_, step) => { if (step === cuts[0]) throw Error('worker lost at ' + cuts.shift()); };
  f.host.native = () => ({ lookup: binding => { lookups.push(binding); return tag(binding, receipt); }, async submitOnce(binding, input) {
    submissions.push([binding, input]); started.resolve(); await proceed.promise; receipt = { ...value }; return tag(binding, receipt);
  } });
  await rejects(a.bind().judge(task.id, a.reply), /worker lost at directory-sync/);
  const active = a.bind().judge(task.id, a.reply);
  await Promise.race([started.promise, active.then(() => { throw Error('judge did not dispatch'); })]);
  const b = await queueJudge(f, 'second', { model: sha('second model'), policy: sha('second policy') });
  const rotated = f.reopen(ownerKey(lead), { cut: b.cut, history: new Map([[a.cut, roster]]) });
  const [claimed, queued] = f.read().rows[0].judgments;
  deepEqual([f.read().revision, claimed, queued.proof.config, queued.claim], [4, { ...initial, claim: expected.digest }, b.cut, undefined]);
  equal(await b.bind().judge(task.id, b.reply), undefined);
  proceed.resolve(); await rejects(active, /worker lost at write/);
  f.host.beforeWrite = () => { receipt.complete = true; };
  const replay = a.bind({}, rotated), observed = await replay.judge(task.id, a.reply), before = f.bytes();
  deepEqual([observed, receipt.complete, lookups, submissions], [value, true, [expected, expected], [[expected, { reply: a.body, proof: a.evidence }]]]);
  deepEqual([await replay.judge(task.id, a.reply), f.bytes()], [value, before]);
  for (const patch of [{ grant: 'rebound' }, { operation: 'act' }]) await rejects(a.bind(patch, rotated).judge(task.id, a.reply), /scope unavailable/);
  replay.revoke(); await rejects(replay.judge(task.id, a.reply), /scope unavailable/);
  deepEqual(await b.bind().judge(task.id, b.reply), { unavailable: true });
  deepEqual([f.read().revision, f.read().rows[0].hold, f.read().rows[0].judgments.map(entry => entry.outcome), lookups.length, submissions.length],
    [7, 'HOLD', [value, { unavailable: true }], 3, 1]);
});
test('judge timeout retains the worker slot and never accepts late evidence', async t => {
  const f = await enrolledFixture(), late = Promise.withResolvers(), signals = [];
  const a = await queueJudge(f, 'first'), b = await queueJudge(f, 'second'), c = await queueJudge(f, 'third');
  t.mock.timers.enable({ apis: ['setTimeout', 'Date'] }); t.mock.method(performance, 'now', Date.now);
  f.host.native = () => ({ lookup(binding, abort) {
    if (signals.push(abort) === 1) { t.mock.timers.tick(1000); return late.promise.then(() => tag(binding, null)); }
    t.mock.timers.setTime(Date.now() + (signals.length === 2 ? 1000 : 1001));
    return tag(binding, { config: b.cut, ...b.manifest.judge, complete: true });
  } });
  deepEqual(await a.bind().judge(task.id, a.reply), { unavailable: true });
  deepEqual([signals[0].aborted, await b.bind().judge(task.id, b.reply), f.read().revision, signals.length], [true, undefined, 6, 1]);
  const before = f.bytes(); late.resolve();
  deepEqual([await a.bind().judge(task.id, a.reply), f.bytes(), signals.length], [{ unavailable: true }, before, 1]);
  for (const [entry, revision, aborted] of [[b, 8, [true, false]], [c, 10, [true, false, false]]])
    deepEqual([await entry.bind().judge(task.id, entry.reply), f.read().revision, signals.map(signal => signal.aborted)], [{ unavailable: true }, revision, aborted]);
});
test('judge captures a synchronous receipt before provider microtask reuse', async t => {
  const f = await enrolledFixture(), a = await queueJudge(f, 'first');
  const verdict = { config: a.cut, ...a.manifest.judge, complete: true }, value = { ...verdict };
  const lookup = t.mock.fn(binding => { queueMicrotask(() => value.complete = false); return tag(binding, value); });
  const submitOnce = t.mock.fn(), cut = f.host.cut = t.mock.fn();
  f.host.native = () => ({ lookup, submitOnce });
  const reader = a.bind(), result = await reader.judge(task.id, a.reply), bytes = f.bytes(), { revision, rows: [row] } = f.read();
  deepEqual([result, row.judgments[0].outcome, await reader.judge(task.id, a.reply)], [verdict, verdict, verdict]);
  deepEqual([revision, row.hold, f.bytes(), value.complete, lookup.mock.callCount(), submitOnce.mock.callCount(),
    cut.mock.calls.map(call => call.arguments[1])], [4, 'HOLD', bytes, false, 1, 0, [...order, ...order]]);
});
