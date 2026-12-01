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
  'record revision, frozen declaration and question expiry': async ({ api, read }) => {
    await rejects(api().write(0, { ...task, hold: 'stale' }), /revision conflict/);
    await rejects(api().write(1, { ...task, declaration: { scope: 'changed' } }), /invalid task declaration/);
    for (const deadline of ['tomorrow', Infinity, NaN, 1800001])
      await rejects(api().write(1, { ...question, deadline }), deadline === 1800001 ? /needs a reason/ : /finite timestamp/);
    await api().write(1, question);
    equal(await api().expire(question.id, 1799999), undefined);
    equal(await api().expire(question.id, 1800000), 3);
    deepEqual(read().rows.map((row, index) => index ? [row.state, row.resolution] : row), [{ ...task, revision: 1 }, ['expired', 'continue']]);
  },
  'frozen action input and concurrent retry': async ({ act, intent, native, store }) => {
    const input = { kind: 'work', settings: { enabled: true } };
    const approved = structuredClone(input);
    store.afterWrite = () => queueMicrotask(() => input.settings.enabled = false);
    for (const candidate of [input, approved]) equal(await act(candidate), undefined);
    await rejects(act(input), /action input changed/);
    native.lookup = async () => native.receipt ?? null;
    native.effect = async input => {
      input.settings.enabled = false;
      return native.receipt = await delay(30, 'done');
    };
    const receipts = await Promise.all([act(approved), act(approved)]);
    deepEqual([intent().input, intent().receipt, native.runs, receipts], [approved, 'done', 2, ['done', 'done']]);
  },
  'retry recovers from the authoritative store after cache loss': async ({ api, act, intent, native, read }) => {
    equal(await act(), undefined);
    await api().write(2, question);
    native.lookup = async () => 'recovered';
    equal(await api().act(task.id, 'action', { kind: 'work' }, native), 'recovered');
    deepEqual([intent().receipt, native.runs, read().rows[1].id], ['recovered', 1, question.id]);
  },
  'whole-reply capture, scoped references and HOLD': async ({ api, act, candidates, read }) => {
    await api().write(1, { id: 'promise:1', kind: 'promise', state: 'open' });
    for (const [index, hold] of ['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.', 'Operator HOLD: do not deploy.'].entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      const before = read().revision;
      equal(await api().write(before, task), before + 1);
      equal(read().rows[0].hold, undefined);
      deepEqual(await api().stop(task.id, reply, reply), { resolved: ['promise:1'], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' });
      const captured = read();
      equal((await api().stop(task.id, reply, reply)).correction, null);
      deepEqual(read(), captured);
      deepEqual(candidates().slice(index * 8).map(row => [row.state, row.span]), [['resolved', reply], ...Array(7).fill(['unresolved', reply])]);
      await rejects(act(), /work held/);
    }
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
  'stale, null, future and inconsistent windows refuse': [{ observed_at: 79 }, null, { observed_at: 201 }, { cycle_started_at: 201 }, { cycle: null }]
    .map(patch => [observe(200, [], [], { patch }), request(), { reason: 'unknown-window' }]),
  'reservation and running identity count once': [reserve,
    [{ ...observe(110, runA, history), running: [{ id: 'a', account_id: account, remaining: 100 }] }, request('b'), { reason: 'admit' }]],
  'reset requires recorded time, exhausted weekly window and stored reset': [
    [observe(100, [], [], { used: 100 }), request(), { reason: 'exhausted' }],
    [reset(100, 100), request(), { reason: 'exhausted' }],
    [reset(101, 0), request(), { reason: 'reset-ineligible' }],
    [reset(101, 100, 0), request(), { reason: 'reset-ineligible' }],
    [reset(101, 100), request(), { reason: 'reset-due' }],
    [reset(101, 100), request(), { reason: 'reset-unconfirmed' }]],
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
    [observe(101, [], [], { gap: true }), request('b'), { reason: 'unknown-clock' }],
    [observe(99), request('b'), { reason: 'unknown-clock' }]],
  'twice-size stop persists after restart and retains reservation until confirmed': [reserve,
    [observe(210, runA, history), null, { atSize: true }],
    [observe(310, runA, history), null, { stop: 'twice-size', 'owned.a.released': undefined }],
    [observe(311, stopped, history), null, { reason: 'unknown-clock', spent: null, stop: 'twice-size', 'owned.a.released': undefined }],
    [observe(312, stopped, [...history, end(310)]), null, { stop: 'twice-size', 'owned.a.released': true }]],
  'paused and quota-wait do not stall': [reserve,
    ['paused'],
    [idle(140), null, { incidents: [] }],
    ['running'],
    [idle(141, 100), null, { incidents: [], stop: 'exhausted' }]],
  'active turn is not a stall': [reserve,
    [observe(140, runA, [...history, ['a', 'turn_completed', 115], ['a', 'turn_started', 116]]), null, { incidents: [] }]],
  'one incident per stall': [reserve,
    [idle(140), null, { incidents: [['stall', 120]] }],
    [idle(141), null, { incidents: [['stall', 120]] }]],
};
for (const [name, trace] of Object.entries(traces)) cases[name] = async ({ api, read, candidates }) => {
  await api().write(1, approval);
  for (const [input, request, expected] of trace) {
    if (typeof input === 'string') await api().write(read().revision, { ...shadowTask, state: input });
    else {
      const verdict = await api().check(task.id, { ...input, request });
      const actual = { ...verdict, incidents: candidates().map(row => [row.reason, row.at]) };
      for (const [key, value] of Object.entries(expected)) deepEqual(key.split('.').reduce((node, part) => node[part], actual), value, key);
    }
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
const checker = import.meta.dirname + '/../.hull/hull.mjs';
const hull = JSON.parse(shell(process.execPath, [checker, 'check', '--base', previous]));
const artifact = 'a'.repeat(64);
const landing = { ...task.declaration, ref: 'refs/heads/main', sha: result, checker: hull.checker,
  paths: [...hull.paths, '.hull/score.json'], components: ['helm'], positive: hull.deltas, checks: ['unit'] };
for (const [name, patch, components = landing.components, accepted = false] of [
  ['refuses wrong base tree', { base: { ...hull.base, tree: hull.candidate.tree } }],
  ['refuses wrong candidate tree', { candidate: { ...hull.candidate, tree: hull.base.tree } }],
  ['refuses modified score baseline', { paths: ['.hull/score.json'] }],
  ['refuses missing delta', { deltas: undefined }],
  ['accepts measured zero delta', { deltas: { helm: { total: 0, production: 0, tests: 0 } } }, [], true],
  ['refuses empty delta', { deltas: {} }, []],
  ['refuses unknown verdict', { verdict: 'unknown' }],
]) test('Hull ' + name, () => equal(landingEvidence({ ...landing, components }, { ...hull, ...patch }, hull.base.tree, hull.candidate.tree), accepted));
const lifecycle = {
  'exact Hull and check receipts land': [[{}, result, 1, 'landed']],
  'moved target requires fresh approval and conditional update': [
    [{ at: moved }],
    [{ fresh: true, race: previous }, 'refused', 1],
    [{ at: moved, fresh: true, action: 'fresh' }, refreshed, 2, 'landed']],
  'checker binding survives matching approval': [[{ declaration: { checker: artifact } }]],
  'candidate must match before Hull': [[{ declaration: { sha: previous }, moveHead: true }]],
  'candidate must match after Hull': [[{ moveHead: true }]],
  'result tree must match actual merge': [[{ result: moved }]],
  'same-task approval required to land': [[{ parent: 'task:other' }]],
  'stale gate refuses': [[{ gateSha: previous }]],
  'supplied receipt cannot hide positive growth': [[{ declaration: { positive: {} }, input: { hull: { ...hull, deltas: {} } } }]],
  'supplied receipt cannot hide changed paths': [[{ declaration: { paths: [] }, input: { hull: { ...hull, paths: [] } } }]],
  'label and commit note alone refuse': [[{ input: { review: undefined, label: 'approved', note: 'Hull-New: helm allow' } }]],
  'interrupted landing stays unknown until receipt and target agree': [
    [{ lost: true }, null, 1],
    [{}, null, 1],
    [{ recover: true, observed: previous }, null, 1],
    [{ recover: true }, result, 1, 'landed']],
  'no-code close requires reviewed artifact hash': [undefined, hull.checker, artifact]
    .map(hash => [{ input: { kind: 'close', artifact: hash } }, ...(hash === artifact ? [artifact, 0, 'closed'] : [])]),
  'unknown retirement stop keeps files': [[{ input: { kind: 'retire' }, stop: 'unknown' }]],
  'retirement requires reachable commits and preserved work': [
    [{ input: { kind: 'retire' }, reachable: false }],
    [{ input: { kind: 'retire' }, work: 'dirty' }],
    [{ input: { kind: 'retire' }, work: 'saved' }, 'cleaned', 2]],
  'execution-time stop becomes unknown after intent': [[{ input: { kind: 'retire' }, loseStop: true }]],
  'execution-time owner changes before second removal': [[{ input: { kind: 'retire' }, transfer: true }, 'refused', 1]],
};
for (const [name, trace] of Object.entries(lifecycle)) cases[name] = async ({ api, act, intent, native, read, store, t }) => {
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
  await store.write(1, { revision: 2, rows: [{ ...task, state: 'reviewed', declaration }, ...(first.parent ? [{ ...task, id: first.parent, declaration }] : []), review] });
  await rejects(api().write(2, { ...read().rows[0], state: 'landed' }), /requires an action receipt/);
  const files = { owned: task.owner, next: task.owner, foreign: 'other', sibling: task.owner };
  let target = previous;
  for (const [step, receipt = 'refused', effects = 0, state = 'reviewed'] of trace) {
    target = step.at ?? target;
    const stop = () => step.loseStop && read().rows[0].actions?.length ? undefined : step.stop ?? 'confirmed';
    if (step.fresh) {
      const revision = read().revision;
      equal(await api().write(revision, { ...review, expected: target, result: refreshed }), revision + 1);
    }
    native.gate = async sha => ({ sha: step.gateSha ?? sha, passed: ['unit'] });
    native.target = async () => step.observed ?? target;
    native.lookup = async () => step.recover ? result : undefined;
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
test('vendored Hull matches the pinned upstream bytes', () => equal(createHash('sha256')
  .update(readFileSync(checker)).digest('hex'), '7351b57b9d4aebcc43e45dc16f0c0a9e012a51fa16c94b3a48dc2bc060402449'));
const roster = sha('offline roster');
const json = path => JSON.parse(readFileSync(path));
const put = (path, value) => writeFileSync(path, JSON.stringify(value));
const identity = path => { const { dev, ino } = lstatSync(path); return [dev, ino]; };
const ownerKey = actor => JSON.stringify([actor.project, actor.lead]);
const lead = { project: 'project', lead: 'lead', worker: task.owner, task: task.id, role: 'lead', subject: 'lead' };
const tag = ({ key, digest, grant }, value) => ({ key, digest, grant, value });
const resultHold = { resolved: [], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' };
function fixture(initial = [task], registrant = lead) {
  const root = mkdtempSync(repo + '/state-'), lock = root + '/helm.lock';
  writeFileSync(lock, '');
  const leases = new Map(), owners = new Map();
  const host = { root, identity: identity(root), lock: identity(lock), owners,
    authenticate: token => leases.get(token), permits: () => true };
  const archive = (policy = observe(100).policy, judge = { model: sha('model'), policy: sha('rules') }) => {
    const manifest = { roster, policy, judge }, cut = sha(manifest), file = root + '/bootstrap-' + cut;
    put(file, manifest);
    return { manifest, cut, file };
  };
  const register = (actor, rows) => {
    const key = ownerKey(actor);
    const taskRows = rows.filter(row => row.kind === 'task');
    const tasks = new Map([...taskRows.map(row => [row.id, { worker: row.owner, protocol: 'v1' }]),
      [actor.task, { worker: actor.worker, protocol: 'v1' }]]);
    const cwd = actor.cwd ?? repo;
    owners.set(key, { cwd, aliases: new Map([[cwd, identity(cwd)]]), tasks, roster, cut: archive().cut });
    return root + '/book-' + hash(key) + '.json';
  };
  const path = register(registrant, initial), read = () => json(path);
  const bind = (patch = {}, opener = host) => {
    const token = Symbol();
    leases.set(token, { ...registrant, ...patch });
    return { ...helm(opener, token), revoke: () => leases.delete(token) };
  };
  const enroll = (rows = initial, revision = 1, actor = registrant, binding = row =>
    ({ ...actor, task: row.parent ?? (row.kind === 'task' ? row.id : actor.task), approver: actor.subject })) => {
    const key = ownerKey(actor);
    register(actor, rows);
    const offlineImport = () => ({ revision, rows: rows.map(row => ({ revision, ...row })) });
    const registered = { ...owners.get(key), offlineImport, binding };
    const offline = { ...host, owners: new Map(owners).set(key, registered) };
    return bind(actor, offline).read(actor.task);
  };
  const write = (expected, row, patch) => bind({ approval: sha([expected, row]), ...patch }).write(expected, row);
  const act = (input = { kind: 'work' }, action = 'action', patch, opener) => bind({ action, operation: input.kind,
    turn: 'turn', grant: action, ...patch }, opener).act(patch?.task ?? registrant.task, action, input);
  const hook = (reply, body, patch, opener) => bind({ role: 'hook', subject: registrant.worker, protocol: 'v1',
    enrollment: 'legacy', turn: 'turn', reply: [reply, sha(body)], ...patch }, opener);
  const check = (input, request, patch) => {
    host.observe = () => input;
    const key = ownerKey({ ...registrant, ...patch }), registration = owners.get(key);
    const next = new Map(owners).set(key, { ...registration, cut: archive(input.policy).cut });
    return bind({ observation: sha(request ?? null), ...patch }, { ...host, owners: next }).check(patch?.task ?? registrant.task, request);
  };
  return { host, archive, register, enroll, read, path, bind, write, act, hook, check };
}
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  const f = fixture([Object.hasOwn(traces, name) ? shadowTask : task]);
  const view = ({ approver, ...row }) => row;
  const read = () => ({ revision: f.read().revision, rows: f.read().rows.map(view) });
  const intent = (id = 'action') => read().rows[0].actions.find(action => action.id === id);
  const store = { write: (revision, data) => { equal(revision, 1); return f.enroll(data.rows, data.revision); } };
  f.host.beforeWrite = () => store.afterWrite?.();
  const native = { runs: 0, lookup: async () => undefined };
  native.run = async (id, input) => {
    const saved = intent(id);
    deepEqual([input, saved.digest], [saved.plan ?? saved.input, sha(saved.input)]);
    native.runs++;
    return native.effect?.(input);
  };
  f.host.native = () => Object.fromEntries(['run', 'lookup', 'target', 'gate', 'preservation', 'remove'].map(method =>
    [method, async (binding, ...args) => tag(binding, await native[method](
      ...(['run', 'lookup', 'remove'].includes(method) ? [binding.key[4]] : []), ...args))]));
  const api = () => ({ write: f.write, expire: (action, now) => f.bind({ action, now }).expire(action, now),
    stop: (id, reply, body) => f.hook(reply, body).stop(id, reply, body),
    check: (_, { request, ...input }) => f.check(input, request),
    act: (_, action, input) => f.act(input, action, {}, { ...f.host }) });
  if (!Object.hasOwn(lifecycle, name)) await f.enroll();
  await prove({ api, act: f.act, candidates: () => read().rows.filter(row => row.kind === 'incident'), read, intent, native, store, t });
});

const otherTask = { ...shadowTask, id: 'task:other' };
test('O02 strict writer refuses a foreign-parent public approval at revision 1', async () => {
  const f = fixture([shadowTask, otherTask]);
  await f.enroll();
  const before = readFileSync(f.path, 'utf8');
  let effects = 0;
  f.host.beforeWrite = () => effects++;
  await rejects(f.write(1, { ...approval, parent: 'task:other' }), /scope unavailable/);
  deepEqual([f.read().revision, readFileSync(f.path, 'utf8'), effects], [1, before, 0]);
});

test('same-task approval required to admit', async () => {
  const foreign = { ...approval, parent: otherTask.id };
  const original = fixture([shadowTask, otherTask]), f = fixture([shadowTask, otherTask]);
  await original.enroll();
  equal(await original.write(1, foreign, { task: otherTask.id }), 2);
  const certified = original.read();
  await f.enroll(certified.rows, certified.revision);
  deepEqual(f.read(), certified);
  const b = f.bind({ task: otherTask.id });
  const signed = { ...foreign, revision: 2, approver: lead.subject };
  deepEqual(await b.read(approval.id), signed);
  equal(await f.bind().read(approval.id), undefined);
  let effects = 0;
  f.host.native = () => { effects++; };
  const result = await f.check(observe(100), request());
  deepEqual([result.reason, result.owned, effects], ['scope', {}, 0]);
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

test('all four public task rewrites preserve a protected operator hold', async () => {
  const f = fixture(), operator = { role: 'operator', subject: 'operator' };
  await f.enroll();
  equal(await f.bind(operator).hold(1, 'protected'), 2);
  for (const [n, body] of ['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.', 'Operator HOLD: do not deploy.'].entries()) {
    const before = f.read().revision;
    equal(await f.write(before, task), before + 1);
    deepEqual(await f.hook(String(n), body).stop(task.id, String(n), body), { ...resultHold, hold: 'protected' });
    deepEqual([(await f.bind().read(task.id)).hold, (await f.bind().read(task.id)).holder], ['protected', operator.subject]);
  }
  const revision = f.read().revision;
  await rejects(f.bind().release(revision), /scope unavailable/);
  await rejects(f.bind({ ...operator, subject: 'other' }).release(revision), /scope unavailable/);
  equal(await f.bind(operator).release(revision), revision + 1);
  equal((await f.bind().read(task.id)).hold, undefined);
});

test('caller, grant and scoped native receipt precede lookup and cached results', async () => {
  const f = fixture(), a = f.act, input = { kind: 'work' }, action = 'work';
  const b = { lead: 'other', subject: 'other', worker: 'second' }, project = { project: 'other-project', cwd: repo + '/clone' };
  git('clone', '-q', '--no-hardlinks', '--no-checkout', repo, project.cwd);
  const replay = { role: 'replay', subject: 'scheduler', issuer: lead.subject };
  const worker = { role: 'worker', subject: task.owner };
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
  const other = { ...lead, ...b };
  const otherPath = f.register(other, []), empty = f.bind(other);
  await f.enroll([], 0, other);
  equal(await empty.read(question.id), undefined);
  await f.write(0, { ...shadowTask, owner: other.worker }, other);
  const saved = readFileSync(f.path, 'utf8');
  await rejects(f.write(f.read().revision, { ...question, parent: otherTask.id }, worker), /scope unavailable/);
  await rejects(f.write(f.read().revision, { ...approval, declaration: task.declaration }, worker), /bound signer/);
  await rejects(a(input, action, { ...worker, operation: 'retire' }), /scope unavailable/);
  await f.check(observe(100), null, { ...b, role: 'scheduler' });
  deepEqual([runs.length, lookups.length, readFileSync(f.path, 'utf8')], [1, 0, saved]);
  equal(await a(input, action, b), 'other receipt');
  await f.enroll([task], 1, { ...lead, ...project });
  equal(await a(input, action, project), 'other receipt');
  deepEqual(runs.map(run => run.key), [lead, other, { ...lead, ...project }].map(actor =>
    [actor.project, actor.lead, task.id, 'act', action]));
  lookup = () => tag(runs[1], 'foreign receipt');
  equal(await a(input, action), undefined);
  lookup = binding => tag({ ...binding, key: [...binding.key, 'step'] }, 'wrong step');
  equal(await a(input, action), undefined);
  lookup = binding => tag(binding, null);
  f.host.permits = () => false;
  await rejects(a(input, action), /scope unavailable/);
  lookup = binding => tag(binding, 'scoped receipt');
  equal(await a(input, action, replay), 'scoped receipt');
  const settled = readFileSync(f.path, 'utf8'), counts = [runs.length, lookups.length];
  for (const patch of [{ ...replay, issuer: 'other' }, { turn: 'other' }, { operation: 'land' }, { grant: 'other' },
    { legacy: 'old' }, worker, { ...b, ...replay }, { task: otherTask.id }, { cwd: '/' }])
    await rejects(a(input, action, patch), /scope unavailable/);
  equal(await a(input, action, replay), 'scoped receipt');
  first.revoke();
  await rejects(first.read(question.id), /scope unavailable/);
  await rejects(first.act(task.id, action, input), /scope unavailable/);
  deepEqual([f.read().revision, json(otherPath).revision, runs.length, lookups.length, readFileSync(f.path, 'utf8')],
    [4, 4, ...counts, settled]);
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
  const before = readFileSync(f.path, 'utf8'), lookups = [];
  f.host.native = () => ({ lookup: binding => { lookups.push(binding); return tag(binding, 'recovered'); } });
  await rejects(f.act(input, 'old'), /scope unavailable/);
  await rejects(f.act(input, 'old', { legacy: 'rebound' }), /scope unavailable/);
  deepEqual([lookups, readFileSync(f.path, 'utf8')], [[], before]);
  equal(await f.act(input, 'old', { legacy: grant.at(-1) }), 'recovered');
  deepEqual([lookups[0].grant, f.read().revision], [grant, 9]);
  const held = fixture();
  await held.enroll([{ ...task, actions: [old] }], 8);
  held.host.native = () => { throw Error('unknown old namespace reached native'); };
  equal(await held.act(input, 'old'), undefined);
  deepEqual(held.read().rows[0].actions, [{ ...old, grant: null }]);
});

test('shadow Stop commits checked capture and intent once', async t => {
  const f = fixture(), body = 'HOLD until review.', reply = 'reply';
  await f.enroll();
  const old = readFileSync(f.path, 'utf8'), { cut, manifest, file } = f.archive();
  const { model, policy } = manifest.judge;
  let turn = 'first', commits = 0;
  const evidence = { project: lead.project, lead: lead.lead, task: task.id, reply, issuer: lead.worker,
    config: cut, model, policy, records: [[task.id, 1, sha(f.read().rows[0])]], receipts: ['a', 'b', 'c'].map(sha) };
  const checked = actor => ({ ...evidence, turn: actor.turn, digest: actor.reply[1] });
  const stop = (text = body, patch, opener) => f.hook(reply, text,
    { enrollment: 'shadow', grant: turn, turn, cut, roster, ...patch }, opener).stop(task.id, reply, text);
  await rejects(stop(), /unbound shadow reply/);
  equal(readFileSync(f.path, 'utf8'), old);
  f.host.checkedReply = checked;
  await rejects(stop(body, { cut: undefined }), /unbound bootstrap/);
  await rejects(stop(body, { protocol: 'other' }), /unbound shadow reply/);
  deepEqual(await stop(), resultHold);
  const next = readFileSync(f.path, 'utf8'), [held, capture] = f.read().rows;
  const key = turn => [lead.project, lead.lead, task.id, 'judge', turn, reply];
  const intent = { key: key(turn), grant: turn, digest: sha(body), proof: { ...evidence, turn, digest: sha(body) }, reply: body, result: resultHold };
  deepEqual(held, { ...JSON.parse(old).rows[0], revision: 2, hold: 'HOLD', judgments: [intent] });
  deepEqual([f.read().revision, capture.revision, capture.kind, capture.state, capture.index, capture.span],
    [2, 2, 'incident', 'unresolved', 0, body]);
  const cached = { ...resultHold, correction: null }, order = ['write', 'file-sync', 'rename', 'directory-sync'];
  for (const [phase, survives] of [['write', false], ['file-sync', false], ['rename', false], ['rename', true], ['directory-sync', true], ['failed-sync', true]]) {
    writeFileSync(f.path, old);
    const calls = [];
    f.host.cut = (file, step) => {
      equal(file, f.path);
      calls.push(step);
      if (phase === 'failed-sync' && step === 'rename') {
        t.mock.method(fs, 'fsyncSync', fd => { equal(fs.fstatSync(fd).isDirectory(), true); throw Error('fsync failed'); }, { times: 1 });
        syncBuiltinESMExports();
      }
      if (step === phase) throw Error('writer lost');
    };
    try { await rejects(stop(), phase === 'failed-sync' ? /fsync failed/ : /writer lost/); }
    finally { t.mock.restoreAll(); syncBuiltinESMExports(); }
    deepEqual(calls, order.slice(0, order.indexOf(phase === 'failed-sync' ? 'rename' : phase) + 1));
    equal(readFileSync(f.path, 'utf8'), calls.includes('rename') ? next : old);
    if (phase === 'rename' && !survives) writeFileSync(f.path, old);
    equal(readFileSync(f.path, 'utf8'), survives ? next : old);
    commits = 0;
    f.host.cut = (_, step) => { if (step === 'directory-sync') commits++; };
    deepEqual(await stop(), survives ? cached : resultHold);
    deepEqual(await stop(), cached);
    deepEqual([readFileSync(f.path, 'utf8'), commits], [next, Number(!survives)]);
  }
  t.mock.method(fs, 'fsyncSync', () => { throw Error('observer sync failed'); }, { times: 1 });
  syncBuiltinESMExports();
  try { await rejects(stop(), /observer sync failed/); }
  finally { t.mock.restoreAll(); syncBuiltinESMExports(); }
  await rejects(stop('Changed'), /reply changed/);
  await rejects(stop(body, { grant: 'other' }), /scope unavailable/);
  for (const [index, original] of evidence.receipts.entries()) {
    evidence.receipts[index] = sha('rebound');
    await rejects(stop(), /evidence changed/);
    evidence.receipts[index] = original;
  }
  for (const field of ['config', 'model', 'policy', 'issuer']) {
    const original = evidence[field];
    evidence[field] = sha('rebound');
    await rejects(stop(), /unbound shadow reply/);
    evidence[field] = original;
  }
  put(file, { ...manifest, judge: { model: sha('replacement'), policy } });
  await rejects(stop(), /bootstrap digest changed/);
  put(file, manifest);
  const replacement = f.archive(manifest.policy, { model: sha('new model'), policy });
  await rejects(stop(body, { cut: replacement.cut }), /unbound bootstrap/);
  const owner = ownerKey(lead), owners = new Map(f.host.owners).set(owner,
    { ...f.host.owners.get(owner), cut: replacement.cut, history: new Map([[cut, roster]]) });
  const reopened = { ...f.host, owners };
  deepEqual(await stop(body, {}, reopened), cached);
  deepEqual([commits, readFileSync(f.path, 'utf8')], [0, next]);
  Object.assign(evidence, replacement.manifest.judge, { config: replacement.cut });
  await rejects(stop(body, { cut: replacement.cut }, reopened), /judge binding changed/);
  turn = 'second';
  deepEqual(await stop(body, { cut: replacement.cut }, reopened), resultHold);
  deepEqual(f.read().rows[0].judgments.map(item => item.key), [key('first'), key('second')]);
  deepEqual([commits, f.read().revision, f.read().rows.filter(row => row.kind === 'incident').length], [1, 3, 2]);
  deepEqual(f.read().rows[0].judgments[0], intent);
});
