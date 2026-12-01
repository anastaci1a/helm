import { deepEqual, equal, rejects } from 'node:assert/strict';
import childProcess from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { tmpdir } from 'node:os';
import { setTimeout as delay } from 'node:timers/promises';
import { after, test } from 'node:test';
import { helm, landingEvidence } from '../src/helm.mjs';
const task = { id: 'task:1', kind: 'task', state: 'declared', owner: 'agent', declaration: { scope: 'proof' } };
const question = { id: 'question:1', kind: 'question', state: 'open', opened: 0, default: 'continue' };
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
  'retry recovers from the authoritative store after cache loss': async ({ api, act, intent, native, read, store }) => {
    equal(await act(), undefined);
    await api().write(2, question);
    native.lookup = async () => 'recovered';
    equal(await api({ read: store.read, write: store.write }).act(task.id, 'action', { kind: 'work' }, native), 'recovered');
    deepEqual([intent().receipt, native.runs, read().rows[1].id], ['recovered', 1, question.id]);
  },
  'whole-reply capture, scoped references and HOLD': async ({ api, act, candidates, read }) => {
    await api().write(1, { id: 'promise:1', kind: 'promise', state: 'open' });
    for (const [index, hold] of ['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.', 'Operator HOLD: do not deploy.'].entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      await api().write(read().revision, task);
      deepEqual(await api().stop(task.id, reply, reply), { resolved: ['promise:1'], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' });
      equal((await api().stop(task.id, reply, reply)).correction, null);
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
  'same-task approval required to admit': [[observe(100), request(), { reason: 'scope' }]],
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
  await api().write(1, name === 'same-task approval required to admit' ? { ...approval, parent: 'task:other' } : approval);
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
for (const [name, trace] of Object.entries({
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
})) cases[name] = async ({ api, act, intent, native, read, store, t }) => {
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
  await store.write(1, { revision: 2, rows: [{ ...task, state: 'reviewed', declaration }, review] });
  await rejects(api().write(2, { ...read().rows[0], state: 'landed' }), /requires an action receipt/);
  const files = { owned: task.owner, next: task.owner, foreign: 'other', sibling: task.owner };
  let target = previous;
  for (const [step, receipt = 'refused', effects = 0, state = 'reviewed'] of trace) {
    target = step.at ?? target;
    const stop = () => step.loseStop && read().rows[0].actions?.length ? undefined : step.stop ?? 'confirmed';
    if (step.fresh) await api().write(read().revision, { ...review, expected: target, result: refreshed });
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
cases['shadow Stop commits checked capture and intent once'] = async ({ api, candidates, read, store }) => {
  const reply = 'HOLD until review.', replyId = 'reply';
  const digest = value => createHash('sha256').update(JSON.stringify(value)).digest('hex');
  const evidence = { project: 'project', lead: 'lead', task: task.id, reply: replyId,
    model: 'm1', policy: 'p1', config: 'c1',
    records: [[task.id, 1, digest(read().rows[0])]], receipts: ['a', 'b', 'c'].map(digest) };
  let turn = 'first', checkedText = reply, writes = 0;
  const shadow = { checkedReply: (id, localReply) => {
    deepEqual([id, localReply], [task.id, replyId]);
    return { ...evidence, turn, digest: digest(checkedText) };
  } };
  const stop = (text = reply) => api(store, shadow).stop(task.id, replyId, text);
  const initial = read();
  await rejects(api(store, {}).stop(task.id, replyId, reply), /unbound shadow reply/);
  deepEqual(read(), initial);
  store.afterWrite = () => { throw Error('failed save'); };
  await rejects(stop(), /failed save/);
  deepEqual(read(), initial);
  store.afterWrite = () => { writes++; };
  const result = { resolved: [], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' };
  deepEqual(await stop(), result);
  const committed = read(), [held, capture] = committed.rows;
  const key = turn => ['project', 'lead', task.id, 'judge', turn, replyId];
  const intent = { key: key(turn), digest: digest(reply), proof: { ...evidence, turn, digest: digest(reply) },
    reply, result };
  deepEqual(held, { ...initial.rows[0], revision: 2, hold: 'HOLD', judgments: [intent] });
  deepEqual([committed.revision, capture.revision, capture.kind, capture.state, capture.index, capture.span],
    [2, 2, 'incident', 'unresolved', 0, reply]);
  deepEqual(await stop(), { ...result, correction: null });
  checkedText = 'Changed';
  await rejects(stop(checkedText), /reply changed/);
  checkedText = reply;
  for (const [index, original] of evidence.receipts.entries()) {
    evidence.receipts[index] = digest('rebound');
    await rejects(stop(), /evidence changed/);
    evidence.receipts[index] = original;
  }
  deepEqual([writes, read()], [1, committed]);
  turn = 'second';
  deepEqual(await stop(), result);
  deepEqual(read().rows[0].judgments.map(item => item.key), [key('first'), key('second')]);
  deepEqual([writes, read().revision, candidates().length], [2, 3, 2]);
  deepEqual(read().rows[0].judgments[0], intent);
};
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  let book = { revision: 1, rows: [{ ...(Object.hasOwn(traces, name) ? shadowTask : task), revision: 1 }] };
  const read = () => structuredClone(book);
  const intent = (id = 'action') => read().rows[0].actions.find(action => action.id === id);
  const store = { read };
  store.write = async (revision, data) => {
    equal(read().revision, revision);
    await store.afterWrite?.();
    book = structuredClone(data);
  };
  const native = { runs: 0, cwd: repo, lookup: async () => undefined };
  native.run = async (id, input) => {
    const saved = intent(id);
    deepEqual([input, saved.digest], [saved.plan ?? saved.input, createHash('sha256').update(JSON.stringify(saved.input)).digest('hex')]);
    native.runs++;
    return native.effect?.(input);
  };
  const api = (adapter = store, shadow) => helm(adapter, repo + '/' + name + '.lock', shadow);
  const act = (input = { kind: 'work' }, id = 'action') => api().act(task.id, id, input, native);
  await prove({ api, act, candidates: () => read().rows.filter(row => row.kind === 'incident'), read, intent, native, store, t });
});
