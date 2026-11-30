import { deepEqual, equal, rejects } from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { setTimeout as delay } from 'node:timers/promises';
import { test } from 'node:test';
import { helm } from '../src/helm.mjs';
const task = { id: 'task:1', kind: 'task', state: 'declared', owner: 'agent', declaration: { scope: 'proof' } };
const question = { id: 'question:1', kind: 'question', state: 'open', opened: 0, default: 'continue' };
const cases = {
  'record revision, frozen declaration and question expiry': async ({ api, rows }) => {
    await rejects(api().write(0, { ...task, hold: 'stale' }), /revision conflict/);
    await rejects(api().write(1, { ...task, declaration: { scope: 'changed' } }), /invalid task declaration/);
    for (const deadline of ['tomorrow', Infinity, NaN])
      await rejects(api().write(1, { ...question, deadline }), /finite timestamp/);
    await rejects(api().write(1, { ...question, deadline: 1800001 }), /needs a reason/);
    await api().write(1, question);
    equal(await api().expire(question.id, 1799999), undefined);
    equal(await api().expire(question.id, 1800000), 3);
    deepEqual(rows()[0], { ...task, revision: 1 });
    deepEqual(rows().slice(1).map(row => [row.state, row.resolution]), [['expired', 'continue']]);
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
  'retry recovers from the authoritative store after cache loss': async ({ api, act, intent, native, rows, store }) => {
    equal(await act(), undefined);
    await api().write(2, question);
    const restarted = api({ read: store.read, write: store.write });
    native.lookup = async () => 'recovered';
    equal(await restarted.act(task.id, 'action', { kind: 'work' }, native), 'recovered');
    deepEqual([intent().receipt, native.runs, rows()[1].id], ['recovered', 1, question.id]);
  },
  'whole-reply capture, scoped references and HOLD': async ({ api, act, capture, candidates, read }) => {
    await api().write(1, { id: 'promise:1', kind: 'promise', state: 'open' });
    for (const [index, hold] of ['HOLD until review.', 'HOLD deployment.', 'HOLD: do not deploy.', 'Operator HOLD: do not deploy.'].entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      await api().write(read().revision, task);
      deepEqual(await capture(reply), { resolved: ['promise:1'], hold: 'HOLD', correction: 'Record a disposition for captured candidates.' });
      equal((await capture(reply)).correction, null);
      deepEqual(candidates().slice(index * 8).map(row => [row.state, row.span]), [['resolved', reply], ...Array(7).fill(['unresolved', reply])]);
      await rejects(act(), /work held/);
    }
  },
};
const [account, alternate, codex] = ['claude:work', 'claude:personal', 'codex:work'];
const accounts = Object.fromEntries([account, alternate, codex].map(id => [id, ['seven_day']]));
const declaration = { scope: 'proof', sha: 'source', tree: 'candidate', target: 'base', checks: ['unit'],
  accounts, size: 100, rateReview: { id: 'bound', rate: 360 } };
const shadowTask = { ...task, state: 'running', declaration };
const approval = { id: 'decision:approval', kind: 'decision', parent: task.id, state: 'approved', declaration };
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
const [previous, moved, result, candidate, base, tree, refreshed] = [...'1234567'].map(ch => ch.repeat(40));
const [checker, map, artifact] = [...'abc'].map(ch => ch.repeat(64));
const snapshot = tree => ({ tree, map, findings: {}, totals: { structure: 0, docs: 0, duplicateOwners: 0, reachIns: 0, components: 1 } });
const hull = { verdict: 'pass', checker, base: snapshot(base), candidate: snapshot(tree), paths: ['src/helm.mjs'],
  deltas: { helm: { total: 1, production: 1, tests: 0 } }, diagnostics: [] };
const plan = { ref: 'refs/heads/main', expected: previous, result, candidate, base, tree, hull, gate: { sha: result, passed: ['unit'] } };
const landing = { scope: 'proof', ref: plan.ref, sha: candidate, checker, paths: [...hull.paths, '.hull/score.json'], checks: ['unit'], positive: hull.deltas };
const refused = 'refused';
const landTraces = {
  'exact Hull and check receipts land': [[{}, result, 1, 'landed']],
  'moved target requires fresh proof and conditional update': [[{ at: moved }, refused, 0],
    [{ review: true, race: previous }, refused, 1], [{ at: moved, review: true, action: 'fresh' }, refreshed, 2, 'landed']],
  'stale or unknown receipt or checks refuse': [[{ hull: { checker: map } }, refused, 0], [{ hull: { candidate: { ...hull.candidate, map: checker } } }, refused, 0],
    [{ hull: { verdict: 'unknown' }, review: true }, refused, 0], [{ gate: { sha: candidate, passed: ['unit'] }, review: true }, refused, 0]],
  'unauthorized path, baseline change or positive delta refuses': [
    [{ hull: { paths: ['secret'] }, review: true }, refused, 0], [{ hull: { paths: ['.hull/score.json'] }, review: true }, refused, 0],
    [{ hull: { deltas: { helm: { total: 1, production: 2, tests: -1 } } }, review: true }, refused, 0]],
  'label and commit note alone refuse': [[{ label: 'approved', note: 'Hull-New: helm allow', noReview: true }, refused, 0]],
  'interrupted landing stays unknown until receipt and target agree': [[{ lost: true }, undefined, 1], [{}, undefined, 1],
    [{ recover: true, observed: previous }, undefined, 1], [{ recover: true }, result, 1, 'landed']],
  'no-code close requires reviewed artifact hash': [[{ kind: 'close' }, refused, 0], [{ kind: 'close', artifact: map }, refused, 0],
    [{ kind: 'close', artifact }, artifact, 0, 'closed']],
  'unknown retirement stop keeps files': [[{ kind: 'retire', stop: 'unknown' }, refused, 0]],
  'confirmed retirement and preserved work clean only owned files': [[{ kind: 'retire', reachable: false }, refused, 0],
    [{ kind: 'retire', work: 'dirty' }, refused, 0], [{ kind: 'retire', work: 'saved' }, 'cleaned', 1]],
};
for (const [name, trace] of Object.entries(landTraces)) cases[name] = async ({ api, read, store }) => {
  const declaration = trace[0][0].kind === 'close' ? task.declaration : landing;
  const review = { ...approval, declaration, plan, artifact };
  await store.write(1, { revision: 2, rows: [{ ...task, state: 'reviewed', declaration }, review] });
  await rejects(api().write(2, { ...read().rows[0], state: 'landed' }), /requires an action receipt/);
  const files = new Map([['owned', { id: 'owned', task: task.id, owner: task.owner }],
    ['foreign', { id: 'foreign', task: task.id, owner: 'other' }], ['other-task', { id: 'other-task', task: 'task:2', owner: task.owner }]]);
  let target = previous;
  let runs = 0;
  for (const [step, receipt, effects, state = 'reviewed'] of trace) {
    target = step.at ?? target;
    const proposedResult = target === moved ? refreshed : result;
    const proposal = { ...plan, expected: target, result: proposedResult, hull: { ...hull, ...step.hull }, gate: step.gate ?? { ...plan.gate, sha: proposedResult } };
    if (step.review) await api().write(read().revision, { ...review, plan: proposal });
    const native = { propose: async () => proposal, target: async () => step.observed ?? target, lookup: async () => step.recover ? result : undefined,
      preservation: async () => ({ task: task.id, owner: task.owner, stop: step.stop ?? 'confirmed', reachable: step.reachable ?? true,
        work: step.work ?? 'clean', resources: [...files.values()] }),
      run: async (actionId, effect) => {
        deepEqual(effect, read().rows[0].actions.find(item => item.id === actionId).plan);
        runs++;
        if (effect.kind === 'land') {
          target = step.race ?? target;
          if (target !== effect.expected) return refused;
          target = effect.result;
          return step.lost ? undefined : target;
        }
        for (const { id } of effect.resources) files.delete(id);
        return 'cleaned';
      } };
    const input = { kind: step.kind ?? 'land', review: step.noReview ? undefined : review.id, artifact: step.artifact, label: step.label, note: step.note };
    equal(await api().act(task.id, step.action ?? 'land', input, native), receipt);
    if (receipt === undefined) equal(read().rows[0].actions[0].receipt, undefined);
    deepEqual([read().rows[0].state, runs, [...files.keys()]], [state, effects, receipt === 'cleaned' ? ['foreign', 'other-task'] : ['owned', 'foreign', 'other-task']]);
  }
};
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  const dir = mkdtempSync(tmpdir() + '/helm-');
  t.after(() => rmSync(dir, { recursive: true }));
  const file = dir + '/book';
  const read = () => JSON.parse(readFileSync(file, 'utf8'));
  writeFileSync(file, JSON.stringify({ revision: 1, rows: [{ ...(Object.hasOwn(traces, name) ? shadowTask : task), revision: 1 }] }));
  const intent = () => read().rows[0].actions[0];
  const store = {
    read,
    write: async (revision, data) => {
      equal(read().revision, revision);
      await store.afterWrite?.();
      writeFileSync(file, JSON.stringify(data));
    },
  };
  const native = {
    runs: 0,
    lookup: async () => undefined,
    run: async (id, input) => {
      const digest = createHash('sha256').update(JSON.stringify(input)).digest('hex');
      deepEqual(intent(), { id, input, digest });
      native.runs++;
      return native.effect?.(input);
    },
  };
  const api = (adapter = store) => helm(adapter, dir + '/lock');
  const act = (input = { kind: 'work' }) => api().act(task.id, 'action', input, native);
  const capture = reply => api().stop(task.id, reply, reply);
  const rows = () => read().rows;
  const candidates = () => rows().filter(row => row.kind === 'incident');
  await prove({ api, act, capture, candidates, read, rows, intent, native, store });
});
