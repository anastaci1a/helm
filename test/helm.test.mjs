import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import childProcess from 'node:child_process';
import { createHash } from 'node:crypto';
import fs, { lstatSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { promisify } from 'node:util';
import { tmpdir } from 'node:os';
import { setImmediate as drain } from 'node:timers/promises';
import { after, test as nodeTest } from 'node:test';
import { helm, landingEvidence } from '../src/helm.mjs';
const test = (name, run) => nodeTest(name, { timeout: 120_000 }, run);
const checkTest = (name, run) =>
  test(name, t => {
    t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
    t.mock.method(performance, 'now', Date.now);
    return run(t);
  });
const { entries, fromEntries, keys } = Object,
  { parse, stringify } = JSON;
const resultHold = {
  resolved: [],
  hold: 'HOLD',
  correction: 'Record a disposition for captured candidates.',
};
const taskId = 'task:1',
  questionId = 'question:1',
  agent = 'agent';
const worker = { role: 'worker', subject: agent };
const proof = { scope: 'proof' },
  task = { id: taskId, kind: 'task', state: 'declared', owner: agent, declaration: proof };
const promiseId = 'promise:1';
const question = { id: questionId, kind: 'question', state: 'open', opened: 0, default: 'continue' };
const denied = run => rejects(run, /scope unavailable/);
const hash = bytes => createHash('sha256').update(bytes).digest('hex'),
  sha = value => hash(stringify(value));
const invalidPolicy = /invalid bootstrap policy/;
function accept(path, state, clock, lock, receipt, binding, plan, { version, deadline }) {
  const fs = require('node:fs'),
    { spawnSync } = require('node:child_process');
  const same = require('node:util').isDeepStrictEqual;
  const read = file => JSON.parse(fs.readFileSync(file));
  const book = fs.openSync(path),
    identity = ({ dev, ino }) => [dev, ino],
    { key, grant, digest } = binding;
  const live = read(state),
    row = read(book).rows.find(row => row.id === key[2]);
  const intent = row?.actions?.find(entry => entry.id === key[4]),
    target = intent?.plan ?? intent?.input;
  if (
    !live.allow ||
    live.version !== version ||
    row?.hold ||
    intent?.receipt ||
    (key[5] === 'stop' && !same(live.failed, intent.input.approval)) ||
    !same([key.slice(0, 5), grant, digest, plan], [intent?.key, intent?.grant, intent?.digest, target])
  )
    return null;
  if (fs.existsSync(receipt)) return read(receipt);
  const pending = receipt + '.tmp',
    stored = {
      ...binding,
      value:
        key[5] === 'stop'
          ? plan.generation
          : plan.kind === 'retire'
            ? require('node:crypto').createHash('sha256').update(JSON.stringify(plan)).digest('hex')
            : 'done',
    };
  fs.writeFileSync(pending, JSON.stringify(stored), { flush: true });
  const fd = fs.openSync(lock);
  try {
    if (
      spawnSync('flock', ['-xn', '3'], { stdio: ['ignore', 'ignore', 'ignore', fd] }).status !== 0 ||
      !same(identity(fs.fstatSync(book)), identity(fs.statSync(path))) ||
      read(clock) >= deadline
    )
      return null;
    if (plan.kind === 'retire' && !key[5]) {
      for (const { id } of plan.resources) {
        const step = receipt + '.' + id;
        if (fs.existsSync(step)) continue;
        fs.writeFileSync(step, 'removed', { flag: 'wx', flush: true });
        if (id === 'a') return null;
      }
    }
    fs.renameSync(pending, receipt);
    return stored;
  } finally {
    fs.closeSync(fd);
    fs.rmSync(pending, { force: true });
  }
}
const cases = {
  'record revision, frozen declaration and question expiry': async ({ f }) => {
    const { write, bind, host } = f;
    await rejects(write(0, { ...task, hold: 'stale' }), /revision conflict/);
    await rejects(write(1, { ...task, declaration: { scope: 'changed' } }), /invalid task declaration/);
    const invalidIds = ['x', 'question:1 x', 'question:' + 'a'.repeat(120), promiseId];
    for (const row of [...invalidIds.map(id => ({ ...question, id })), { ...task, kind: ['task'] }])
      await rejects(write(1, row), /invalid record identity/);
    for (const deadline of ['tomorrow', Infinity, NaN, 1800001])
      await rejects(
        write(1, { ...question, deadline }),
        deadline === 1800001 ? /needs a reason/ : /finite timestamp/,
      );
    const writer = bind({ approval: sha([1, question]) });
    host.beforeWrite = writer.revoke;
    await denied(writer.write(1, question));
    host.beforeWrite = undefined;
    await write(1, question);
    for (const [action, at, now] of [
      ['question:2', 1800000, 1800000],
      [questionId, Infinity, Infinity],
      [questionId, 1, 1800000],
    ])
      await denied(bind({ action, now: at }).expire(questionId, now));
    for (const [now, revision] of [
      [1799999, undefined],
      [1800000, 3],
    ])
      equal(await bind({ action: questionId, now }).expire(questionId, now), revision);
    deepEqual(
      f.book.rows.map((row, index) => (index ? [row.state, row.resolution] : row)),
      [{ ...task, revision: 1 }, ['expired', 'continue']],
    );
    await denied(write(3, { ...question, state: 'answered', resolution: 'pause' }));
    const overQuota = emptyAt().policy.accounts;
    overQuota[account].windows.seven_day.quota = 101;
    for (const patch of [{ slots: 0 }, { stallSeconds: 0.5 }, { accounts: overQuota }])
      await rejects(
        f.check({ ...firstObservation, policy: { ...firstObservation.policy, ...patch } }, null),
        invalidPolicy,
      );
    const { cut } = f.archive({ ...firstObservation.policy, slots: 1.5 });
    await rejects(bind({}, f.reopen({ cut })).read(taskId), invalidPolicy);
    await denied(write(3, { ...task, state: 'reviewed' }));
    await write(3, { ...task, state: 'ready' });
    await write(4, { ...approval, declaration: proof, result: 'r' });
    equal(f.row.state, 'reviewed');
    await rejects(write(5, { ...approval, state: 'open' }, worker), /bound signer/);
  },
  'mid-turn answer governs work': async ({ f: { write, bind, act }, native }) => {
    const answer = { ...question, state: 'answered', resolution: 'pause' },
      work = { kind: 'work', question: questionId, choice: question.default };
    await write(1, question);
    await denied(act(work, 'action', worker));
    for (const row of [
      { ...question, resolution: 'pause' },
      { ...question, state: 'answered' },
    ])
      await rejects(write(2, row), /invalid record identity/);
    for (const [row, patch] of [
      [answer, worker],
      [{ ...question, state: 'expired', resolution: question.default }],
    ])
      await denied(write(2, row, patch));
    await write(2, answer);
    await denied(write(3, question));
    await denied(write(3, { ...answer, resolution: question.default }));
    equal(await bind({ now: 1800000, action: questionId }).expire(questionId, 1800000), undefined);
    native.effect = plan => plan.choice;
    equal(await act(work, 'action', worker), answer.resolution);
  },
  'native replay': async ({ f, act, intent, t }) => {
    const { host, path } = f,
      input = { kind: 'work', enabled: true },
      replay = { role: 'replay', issuer: lead.subject };
    const state = path + '.permit',
      provider = state + '.lock',
      clock = path + '.clock';
    const receipt = ({ key }) => path + '.' + sha(key);
    let arrival;
    const execute = (binding, plan, limits) => {
      const job = execFile('flock', [
        provider,
        process.execPath,
        '-e',
        'console.log(JSON.stringify((' + accept.toString() + ')(...JSON.parse(process.argv[1]))))',
        stringify([path, state, clock, host.root + '/helm.lock', receipt(binding), binding, plan, limits]),
      ]);
      if (arrival) job.child.once('spawn', arrival);
      return job.then(({ stdout }) => parse(stdout));
    };
    writeFileSync(provider, '');
    const authority = (allow, change) =>
      withDiskLock(
        f,
        async () => {
          await change?.();
          put(state, { allow: allow ?? f.read(state).allow, version: host.version() });
        },
        provider,
      );
    host.revoke = change => authority(null, change);
    await authority(true);
    put(clock, Date.now());
    let lose,
      arrivals = 0;
    const twice = Promise.withResolvers();
    const plan = retirePlan(resourcesFor(['a', 'b']));
    const retry = { ...generation, approval: ['7', 'old'] };
    host.native = () => ({
      lookup: binding => (fs.existsSync(receipt(binding)) ? f.read(receipt(binding)) : tag(binding, null)),
      preservation: binding => tag(binding, plan),
      async submitOnce(binding, plan, limits) {
        if (binding.key[4] === 'work' && lose) {
          if (++arrivals === 2) twice.resolve();
          await twice.promise;
        }
        if (plan.kind === 'retire' && binding.key[5]) equal(binding.key[5], 'stop');
        const receipt = execute(binding, plan, limits);
        plan.enabled = false;
        if (!lose || binding.key[5] === 'stop') return receipt;
        await receipt;
      },
    });
    const changed = { ...input };
    host.cut = (_, phase) => {
      changed.enabled = false;
      crashAfterSave(_, phase);
    };
    await rejects(act(changed, 'work'), /restart/);
    await rejects(act(changed, 'work'), /action input changed/);
    delete host.cut;
    const binding = tag(intent('work'), undefined),
      claimed = f.rev;
    const limits = { version: host.version(), deadline: Date.now() + 1000 };
    let pending;
    const queue = () =>
      new Promise(resolve => {
        arrival = resolve;
        pending = execute(binding, input, limits);
      });
    await authority(false, queue);
    equal(await pending, null);
    await authority(true, async () => {
      await queue();
      equal(await f.write(f.rev, question), claimed + 1);
      t.mock.timers.setTime(limits.deadline);
      put(clock, Date.now());
    });
    equal(await pending, null);
    limits.deadline = Date.now() + 1;
    equal(await execute({ ...binding, digest: 'changed' }, input, limits), null);
    const operator = f.bind({ role: 'operator', subject: 'operator' });
    await operator.hold(f.rev, 'hold');
    equal(await execute(binding, input, limits), null);
    await operator.release(f.rev);
    lose = true;
    host.deadline = () => limits.deadline;
    deepEqual(await Promise.all([act(input, 'work', replay), act(input, 'work')]), [undefined, undefined]);
    delete host.deadline;
    deepEqual(f.read(receipt(binding)), tag(binding, 'done'));
    lose = false;
    equal(await act(input, 'work', replay), 'done');
    deepEqual([f.rev, intent('work').receipt, arrivals], [claimed + 4, 'done', 2]);
    lose = true;
    put(state, { ...f.read(state), failed: retry.approval });
    equal(await act(retry, 'retire'), undefined);
    const saved = intent('retire'),
      root = receipt(saved),
      sealed = sha(plan);
    const successor = receipt({ key: [...saved.key, 'stop'] }),
      issued = identity(successor);
    deepEqual(saved.plan, plan);
    const leaves = plan.resources.map(({ id }) => root + '.' + id);
    deepEqual(leaves.map(fs.existsSync), [true, false]);
    equal(await act(retry, 'retire', replay), undefined);
    deepEqual([leaves.map(fs.existsSync), identity(successor)], [[true, true], issued]);
    equal(f.read(root).value, sealed);
    host.native = () => ({ lookup: binding => f.read(receipt(binding)) });
    equal(await act(retry, 'retire', replay), sealed);
    host.native = () => {
      throw Error('settled');
    };
    equal(await act(retry, 'retire', replay), sealed);
  },
  'whole-reply capture, scoped references, HOLD and a protected operator hold': async ({
    f,
    act,
    candidates,
  }) => {
    await f.write(1, { id: promiseId, kind: 'promise', state: 'open' });
    const operator = f.bind({ role: 'operator', subject: 'operator' });
    for (const [actor, verb] of [
      [{ role: 'operator', subject: '' }, 'hold'],
      [{ subject: 'other' }, 'read'],
      [{ role: 'worker' }, 'read'],
    ])
      await denied(f.bind(actor)[verb](...(verb === 'hold' ? [f.rev, 'protected'] : [taskId])));
    for (const [index, hold] of Array(2)
      .fill([
        'HOLD until review.',
        'hold deployment.',
        'HOLD: do not deploy.',
        'Operator HOLD: do not deploy.',
      ])
      .flat()
      .entries()) {
      const reply = `promise:1 done; I will send.\nIf approved:\n“I will not run.\nI will never deploy.”\n${hold} A workaround. A failure. We decided.`;
      const before = f.rev,
        held = index < 4 ? ['HOLD'] : ['protected', 'operator'];
      equal(await f.write(before, task), before + 1);
      if (index === 4) equal(await operator.hold(before + 1, 'protected'), before + 2);
      deepEqual(
        [f.row.hold, (await f.bind().read(taskId)).holder],
        index < 4 ? [undefined, undefined] : held,
      );
      deepEqual(await f.stop(String(index), reply), {
        resolved: [promiseId],
        hold: held[0],
        correction: resultHold.correction,
      });
      const captured = f.book;
      equal((await f.stop(String(index), reply)).correction, null);
      deepEqual(f.book, captured);
      deepEqual(
        candidates()
          .slice(index * 8)
          .map(row => [row.state, row.span]),
        [['resolved', reply], ...Array(7).fill(['unresolved', reply])],
      );
      await rejects(act(), /work held/);
    }
    const { revision } = f.book;
    for (const actor of [{}, { role: 'operator', subject: 'other' }])
      await denied(f.bind(actor).release(revision));
    deepEqual([await operator.release(revision), f.row.hold], [revision + 1, undefined]);
    equal((await f.stop('x', 'UPHOLD HOLDING.')).hold, undefined);
  },
};
const accountIds = ['claude:work', 'claude:personal', 'codex:work'],
  [account, alternate, codex] = accountIds;
const accounts = fromEntries(accountIds.map(id => [id, ['seven_day']]));
const shadowTask = {
  ...task,
  state: 'running',
  declaration: {
    ...task.declaration,
    sha: 'source',
    tree: 'candidate',
    target: 'base',
    checks: ['unit'],
    accounts,
    size: 100,
    rateReview: { id: 'bound', rate: 360 },
  },
};
const approvalId = 'decision:approval',
  approval = {
    id: approvalId,
    kind: 'decision',
    parent: taskId,
    state: 'approved',
    declaration: shadowTask.declaration,
  };
const source = {
  plan: null,
  approval: approvalId,
  target: 'base',
  hull: { verdict: 'pass', base: { tree: 'base' }, candidate: { tree: 'candidate' } },
  gate: { sha: 'source', passed: ['unit'] },
};
const running = (id, active_since, account_id = account, activity = 'busy') => ({
  id,
  account_id,
  active_since,
  activity,
  availability: 'running',
  live_activity: { state: activity === 'idle' ? 'turn_ended' : 'working' },
});
const stoppedSession = id => ({ id, account_id: account, availability: 'stopped' });
const stopped = [stoppedSession('a')];
const start = (at, id = 'a', source = 'startup') => [id, 'session_started', at, { source }];
const stop = (at, id = 'a', detail = { reason: 'prompt_input_exit' }) => [id, 'session_ended', at, detail];
const a1 = start(110),
  history = [a1],
  closed = [a1, stop(120)],
  runA = [running('a', 110)];
const request = (id = 'a', target = account) => ({ id, account: target, ...proof });
const epoch = 'one';
const observe = (
  now,
  sessions = [],
  journal = [],
  { used = 0, patch = {}, name = 'seven_day', pricing, slots = 4, first = 1, cut, snapshot, page } = {},
) => {
  const window = patch && {
    fresh: true,
    current: true,
    observed_at: now,
    cycle: 'week',
    cycle_started_at: 1,
    resets_at: 10000,
    used_percent: used,
    ...patch,
  };
  const pace = {
    windows: {
      [name]: {
        baseline: used,
        gross: 0,
        edges: [used + 18.75, used + 25],
        until: 10000,
        cycle: 'week',
        ...pricing,
      },
    },
  };
  const events = journal.map(([session_id, kind, at, detail = {}, provider = 'claude'], index) => ({
    seq: index + first,
    session_id,
    provider,
    source: provider === 'claude' && !kind.startsWith('run_') ? 'hook' : 'supervisor',
    kind,
    at,
    detail,
  }));
  return {
    now,
    source,
    policy: { slots, stallSeconds: 20, accounts: fromEntries(accountIds.map(id => [id, pace])) },
    usage: {
      result: {
        accounts: accountIds.map(account_id => ({ account_id, meter: { windows: { [name]: window } } })),
      },
    },
    state: { result: { snapshot: { observed_at: now, fresh: true, current: true, ...snapshot }, sessions } },
    events: {
      result: {
        cursor: events.length + first - 1,
        gap: false,
        more: false,
        events,
        cut: { epoch, open_gaps: [], dropped: null, oldest: { seq: first }, ...cut },
        ...page,
      },
    },
  };
};
const idle = (now, used, patch, first = 'turn_completed') =>
  observe(now, [running('a', 110, account, 'idle')], [...history, ['a', first, 120], ['a', 'idle', 125]], {
    used,
    patch,
  });
const emptyAt = (options, now = 100) => observe(now, [], [], options);
const reserved = 'reservation',
  replayed = 'existing-grant';
const req = request(),
  nextRequest = request('b'),
  noClock = 'unknown-clock',
  sr = ['a', 'run_started', 109, { start: 109, start_latest: 111 }];
const uncovered = { session_id: 'a', to: 119 },
  edit = (input, change) => (change(input), input);
const activeAt = (now, options) => observe(now, runA, history, options);
const poll = (sessions, ...journal) => observe(130, sessions, journal);
const gapAt = gap => poll(runA, a1, ['a', 'run_gap', 120, gap]),
  cutAt = cut => activeAt(131, { cut });
const endedAt = (now, end) => observe(now, stopped, [...history, stop(end)]);
const visitor = observe(100, [{ ...running('x', 90), visitor: true }]);
const firstObservation = emptyAt();
const admitted = { reason: 'admit', underuse: true };
const reserve = [firstObservation, admitted, req];
const otherTree = { tree: 'other' };
const evidence = (patch, hullPatch) => [
  { ...firstObservation, source: { ...source, ...patch, hull: { ...source.hull, ...hullPatch } } },
  'evidence',
  req,
];
const unknownPolicy = 'unknown-policy';
const twiceSize = 'twice-size';
const quiet = { incidents: [] };
const stall = { incidents: [['stall', 120]] };
const prefixEvent = ['z', 'idle', 90];
const prefix = { first: 5 },
  lostMark = { first: 6 };
const retained = cut => observe(130, runA, [prefixEvent, a1], { ...prefix, cut });
const unknownClock = { reason: noClock, spent: null };
const observed = spent => ({ reason: 'observed', spent });
const refusesClock = (...inputs) => inputs.map(input => [input, unknownClock]);
const startWith = detail => poll([running('a', 120)], ['a', 'session_started', 120, detail]);
const endWith = (reason, roster = stopped) => poll(roster, a1, stop(120, req.id, { reason }));
const delayed = at => ({ ...world([...closed, start(135)], at), now: 160 });

const traces = {
  'stale roster recovers': [[{ ...firstObservation, revision: 'stale' }, unknownPolicy, req], reserve],
  'non-current, null, future and inconsistent windows refuse': [
    null,
    { observed_at: 201 },
    { cycle_started_at: 201 },
    { cycle: null },
    { fresh: false },
    { current: undefined },
    { used_percent: 101 },
    { used_percent: -1 },
    { cycle: 1 },
    { cycle: '' },
    { cycle_started_at: null },
    { resets_at: '1000' },
  ].map(patch => [emptyAt({ patch }, 200), 'unknown-window', req]),
  'an absent provider epoch cannot authorize a grant': [
    [emptyAt({ cut: { epoch: undefined } }), unknownClock, req],
  ],
  'a rebuilt log past a grant cut refuses': [
    [endedAt(115, 114), 'admit', nextRequest],
    [endedAt(120, 113), noClock],
    [endedAt(121, 114), 'observed'],
  ],
  'an exhausted weekly window refuses': [[emptyAt({ used: 100 }), 'exhausted', req]],
  'evidence, scope and sid refuse': [
    evidence({ target: 'other' }, { base: otherTree }),
    evidence({}, { verdict: 'fail' }),
    ...['base', 'candidate'].map(key => evidence({}, { [key]: otherTree })),
    ...[[], 'unit'].map(passed => evidence({ gate: { ...source.gate, passed } })),
    [firstObservation, 'scope', { ...req, scope: 'other' }],
    ...['a b', ['a'], 1].map(id => [firstObservation, 'reservation', request(id)]),
    [visitor, reserved, request('x')],
    [visitor, 'admit', req],
  ],
  'invalid account and usage below the pace baseline are unknown policy': [
    [firstObservation, unknownPolicy, request('a', 0)],
    [emptyAt({ used: 50, patch: { used_percent: 10 } }), unknownPolicy, req],
  ],
  'every provider prices its runs from supervisor boundaries': [
    [firstObservation, admitted, request('a', codex)],
    [observe(110, [running('a', 100, codex)], [['a', 'turn_started', 100, {}, 'codex']]), unknownClock],
    [observe(130, [running('a', 109, codex)], [[...sr, 'codex']]), observed(21)],
    [observe(131, [running('a', 109, codex)], [sr]), noClock],
  ],
  'concurrent runtime sums and compaction keeps counting': [
    reserve,
    [firstObservation, 'admit', nextRequest],
    [emptyAt({ pricing: { gross: 20 } }), 'pacing', request('c')],
    [
      observe(
        150,
        [...runA, running('b', 120)],
        [...history, start(120, 'b'), ['a', 'compacted', 125], start(125, 'a', 'compact')],
      ),
      { spent: 70 },
    ],
  ],
  'event gap and backward time hold work': [
    reserve,
    ...['gap', 'more'].map(flag => [emptyAt({ page: { [flag]: true } }, 101), noClock, nextRequest]),
    [observe(99), noClock, nextRequest],
    [emptyAt({ snapshot: { current: false } }, 102), noClock, nextRequest],
  ],
  'twice-size stop persists after restart and retains reservation until confirmed': [
    reserve,
    [activeAt(210), { atSize: true, reason: 'reservation' }, nextRequest],
    [activeAt(310), { stop: twiceSize }],
    [observe(311, stopped, history), { reason: noClock, spent: null, stop: twiceSize }],
    [endedAt(312, 310), { stop: twiceSize, spent: 200 }],
  ],
  'paused and quota-wait do not stall': [
    reserve,
    ['paused'],
    [idle(140), quiet],
    ['running'],
    [idle(140, 0, null), quiet],
    [idle(141, 100), { ...quiet, stop: 'exhausted' }],
    [activeAt(142), { reason: 'stop-pending', stop: 'exhausted' }, nextRequest],
  ],
  'active turn is not a stall': [
    reserve,
    [observe(140, runA, [...history, ['a', 'turn_completed', 115], ['a', 'turn_started', 116]]), quiet],
  ],
  'idle starts the stall clock': [reserve, [idle(140, 0, {}, 'idle'), stall]],
  'one incident per stall': [reserve, [idle(139), quiet], ...[140, 141].map(now => [idle(now), stall])],
  'GAP1, N2, N3: uncovered intervals and drops hold grants': [
    reserve,
    [gapAt(uncovered), noClock],
    [gapAt({ ...uncovered, covered_by: 'peer' }), 'observed'],
    [gapAt({ ...uncovered, to: 100 }), 'observed'],
    [cutAt({ open_gaps: [{ account_id: null }] }), noClock],
    [cutAt({ open_gaps: [{ account_id: alternate, session_id: 'a' }] }), 'observed'],
    ...refusesClock(cutAt({ open_gaps: undefined }), cutAt({ dropped: 1 })),
  ],
  'H2 requires every live grant mark in the retained prefix': [
    [observe(100, [], [prefixEvent], prefix), admitted, req],
    [retained({ epoch: 'two' }), unknownClock, nextRequest],
    ...[
      null,
      { run_at: 1, through_seq: 4 },
      4,
      {},
      { through_seq: 3 },
      { through_seq: 5 },
      { through_seq: '4' },
    ].map((dropped, i) => [retained({ dropped }), i < 2 ? 'observed' : noClock]),
    [activeAt(131, { ...lostMark, cut: { dropped: { through_seq: 5 } } }), noClock],
    [activeAt(131, lostMark), noClock],
    ['dropped'],
    [observe(132, stopped, closed, lostMark), noClock],
  ],
  'each fail-closed clock guard holds the clock': [
    reserve,
    ...refusesClock(
      activeAt(130, { snapshot: { fresh: false } }),
      activeAt(130, { page: { events: null } }),
      activeAt(130, { page: { cursor: 2 } }),
      poll(null, a1),
      edit(observe(130, runA, [a1, ['a', 'turn_started', 115]], { page: { cursor: 3 } }), i => {
        i.events.result.events[1].seq = 3;
      }),
      poll(runA, a1, ['a', 'turn_started', 115, {}, 'codex']),
      poll([running('a', 125)], ...closed, start(125, 'a', 'other')),
      poll(stopped, stop(120)),
    ),
  ],
  'N1, LIVE-RS: SR-1 runs price starts in any order': [
    reserve,
    [poll([running('a', 109)], a1, sr), 'observed'],
    [poll(stopped, sr, a1, ['a', 'run_ended', 125]), observed(15)],
    [poll(runA, a1, sr, sr), noClock],
    [poll([running('a')], sr), noClock],
  ],
  'clock rejects incomplete input': refusesClock(
    observe(130, {}),
    emptyAt({ page: { events: {} } }, 130),
    edit(emptyAt(), i => delete i.state.result.sessions),
    ...['fresh', 'current'].map(key => edit(emptyAt(), i => delete i.state.result.snapshot[key])),
    ...['events', 'cursor'].map(key => edit(emptyAt(), i => delete i.events.result[key])),
    ...[{ fresh: 'true' }, { current: 'true' }, { observed_at: '130' }].map(snapshot =>
      emptyAt({ snapshot }, 130),
    ),
  ),
  'retained page boundaries': [
    ...refusesClock(
      ...[{ seq: 4 }, { seq: 6 }, null].map(oldest => retained({ oldest })),
      observe(130, [], [prefixEvent], { first: '5', page: { cursor: '05' } }),
      ...[0, '1'].map(cursor => activeAt(130, { page: { cursor } })),
      ...[1, '2'].map(seq =>
        edit(poll(runA, a1, ['a', 'idle', 115], ['a', 'idle', 120]), i => {
          i.events.result.events[1].seq = seq;
        }),
      ),
    ),
    [cutAt({ oldest: null }), observed(0)],
  ],
  'a tracked event identifies its provider': [
    reserve,
    ...[undefined, 'other', ['claude']].map(provider => [
      edit(activeAt(130), i => {
        i.events.result.events[0].provider = provider;
      }),
      unknownClock,
    ]),
  ],
  'a start needs a source': [
    reserve,
    ...refusesClock(startWith({}), poll(runA, a1, ['a', 'session_started', 120])),
  ],
  'resume opens a run': [reserve, [startWith({ source: 'resume' }), observed(10)]],
  'end reasons govern closure': [
    reserve,
    ...refusesClock(endWith(), endWith(undefined, runA), endWith(1), endWith(' \t')),
    ...['other', 'logout'].map(reason => [endWith(reason), observed(10)]),
    [endWith('clear', runA), observed(20)],
    [observe(150, runA, [...history, start(125, 'a', 'clear')]), observed(40)],
  ],
  'current observations price and future observations refuse': [
    reserve,
    [delayed(130), { spent: 10 }],
    [delayed(161), noClock],
  ],
  'SR-1 and hook boundaries price one run and require its cut': [
    [emptyAt({ patch: { cycle_started_at: 0 } }, 0), 'admit', req],
    ...[109, undefined].map(start_latest => [
      poll(runA, a1, ['a', 'run_started', 109, { start: 111, start_latest }]),
      noClock,
    ]),
    [poll([running('a', 0)], start(0)), observed(130)],
    [poll(runA, a1, sr), observed(20)],
    ...[105, 115].map(at => [poll([running('a', at)], start(at), sr), observed(21)]),
    [poll([running('a', 5)], start(0), start(5)), noClock],
    [poll(stopped, ...closed, ['a', 'run_ended', 125]), observed(10)],
    [poll(stopped, sr, ['a', 'run_ended', 120], stop(121)), observed(11)],
    ...refusesClock(
      emptyAt(lostMark, 130),
      emptyAt({ cut: { dropped: undefined } }, 130),
      observe(130, [], [prefixEvent], prefix),
    ),
    [emptyAt({ cut: { open_gaps: [{ session_id: 'b' }] } }, 130), observed(0)],
  ],
};
for (const availability of ['running', undefined])
  traces['orphan SID ' + availability] = [
    [observe(100, [{ ...running('x', 90), availability }]), noClock, req],
  ];
const balanced = { reason: 'admit', underuse: false },
  paced = { reason: 'pacing', underuse: false };
const weeklyEdges = [7500, 9000, 100, 0, 0];
// The exporter folds prior and hysteresis into the bounds; the errors only widen the interval.
for (const [band, edges, rows, pricing] of [
  [
    'ordinary',
    weeklyEdges,
    [[89.002], [89.00499], [89.005], [89.00501, paced], [73.99499, admitted], [73.995], [73.99501]],
  ],
  ['error interval', [7500, 9000, 100, -15, 15], [[77, paced]]],
  [
    'quota, baseline, gross and horizon',
    [7500, 9000, 50, 0, 0],
    [[48.5], [48.625, paced]],
    { baseline: 10, gross: 4, until: 125 },
  ],
  ['lone hard bound', [0, 0.5], [[0, paced]], { gross: undefined }],
  ['lone quota', weeklyEdges, [[74.5], [90.5, paced]], { gross: undefined }],
])
  for (const [used, expected = balanced] of rows)
    traces['A3 ' + band + ' ' + used] = [
      [emptyAt({ used, pricing: { baseline: 0, until: 110, edges, ...pricing } }), expected, req],
    ];

const diskCap = 50 * 2 ** 30;
const diskSample = {
  source: 'allocated',
  root: '/workspace',
  boot: 'boot',
  complete: true,
  startedAt: 0,
  finishedAt: 1,
  bytes: diskCap,
};

const low = 42_920_000_000,
  high = 56_010_000_000;
const unknownDisk = 'unknown-host',
  overCap = 'disk.cap';
for (const [reason, now, samples] of [
  [
    unknownDisk,
    1,
    [
      null,
      { complete: false },
      { finishedAt: 2 },
      ...[-1, 0.5].map(bytes => ({ bytes })),
      ...['root', 'source', 'boot'].map(key => ({ [key]: 'wrong' })),
    ],
  ],
  [unknownDisk, 45, [{ finishedAt: 45 }]],
  [unknownDisk, 180, [{ bytes: diskCap }, { bytes: diskCap + 1 }]],
  ['admit', 179, [{}]],
  [overCap, 179, [{ bytes: diskCap + 1 }]],
])
  for (const sample of samples)
    traces['H6 disk ' + now + ' ' + stringify(sample)] = [
      [firstObservation, reason, sample ? req : { ...req, disk: diskSample }, { sample, now }],
    ];
const grants = f => f.row.shadow?.grants.length ?? 0;

async function checkClock(f, ...args) {
  const before = f.bytes,
    result = await f.check(...args);
  if (result.spent === null) equal(f.bytes, before);
  return result;
}
for (const [name, trace] of entries(traces))
  cases[name] = async ({ f, candidates }) => {
    for (const [input, expected, request = null, disk] of trace) {
      if (typeof input === 'string') {
        await f.write(f.rev, { ...shadowTask, state: input });
        continue;
      }
      let wakes = 0;
      if (disk) {
        const { sample, now } = disk;
        Object.assign(f.slot, { sample: sample && { ...diskSample, ...sample }, now });
        if (now === 180 && sample.bytes > diskCap) f.host.disk.refresh = () => wakes++;
      }
      const actual = {
        ...(await checkClock(f, input, request)),
        incidents: candidates().map(row => [row.reason, row.at]),
      };
      for (const [key, value] of entries(typeof expected === 'string' ? { reason: expected } : expected))
        deepEqual(actual[key], value, key);
      if (disk) equal(grants(f), Number(expected === 'admit'));
      if (f.host.disk.refresh) {
        await drain();
        equal(wakes, 1);
      }
    }
  };
const repo = mkdtempSync(tmpdir() + '/hull-');
after(() => rmSync(repo, { recursive: true }));
const { execFileSync } = childProcess,
  execFile = promisify(childProcess.execFile);
const shell = (bin, args) =>
  execFileSync(bin, args, { cwd: repo, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
const git = (...args) => shell('git', ['-c', 'user.name=Helm', '-c', 'user.email=helm@example.com', ...args]);
git('clone', '-q', '--shared', '--no-checkout', import.meta.dirname + '/..', '.');
git('checkout', '-q', '--detach', 'b892ea15614ef7019addad91f2cc4e05fd419264');
const [previous, result] = git('rev-parse', 'HEAD^', 'HEAD').split('\n');
const moved = git('commit-tree', previous + '^{tree}', '-p', previous, '-m', 'target moved'),
  refreshed = git('commit-tree', 'HEAD^{tree}', '-p', moved, '-p', result, '-m', 'rebuilt merge');
const checker = import.meta.dirname + '/../.hull/hull.mjs',
  artifact = 'a'.repeat(64);
const hull = parse(shell(process.execPath, [checker, 'check', '--base', previous]));
const landing = {
  ...task.declaration,
  ref: 'refs/heads/main',
  sha: result,
  checker: hull.checker,
  paths: [...hull.paths, '.hull/score.json'],
  components: ['helm'],
  positive: hull.deltas,
  checks: ['unit'],
};
const zero = { total: 0, production: 0, tests: 0 },
  baseTree = hull.base.tree;
for (const [name, patch, declaration = {}, accepted = false] of [
  ['wrong base tree', { base: { ...hull.base, tree: hull.candidate.tree } }],
  ['wrong candidate tree', { candidate: { ...hull.candidate, tree: baseTree } }],
  ['modified score baseline', { paths: ['.hull/score.json'] }],
  ['missing delta', { deltas: undefined }],
  ['measured zero delta', { deltas: { helm: zero } }, { components: [] }, true],
  ['empty delta', { deltas: {} }, { components: [] }],
  ['string paths', {}, { paths: hull.paths.map(path => 'x/' + path + '.bak').join(',') }],
  ['unknown verdict', { verdict: 'unknown' }],
  ['unmeasured component', {}, { components: ['helm', 'ghost'] }],
  ['string delta', { deltas: { ...hull.deltas, helm: { ...hull.deltas.helm, total: '-1e9' } } }],
  ['undeclared growth', { deltas: { ...hull.deltas, hull: { ...zero, total: 1 } } }],
  ['unmeasured base map', { base: { tree: baseTree } }],
])
  test('Hull ' + (accepted ? 'accepts ' : 'refuses ') + name, () =>
    equal(
      landingEvidence({ ...landing, ...declaration }, { ...hull, ...patch }, baseTree, hull.candidate.tree),
      accepted,
    ),
  );
const crashAfterSave = (_, phase) => {
  if (phase === 'directory-sync') throw Error('restart');
};
const generation = { kind: 'retire', session: 'session', generation: 'g' },
  retire = { input: generation };
const resourcesFor = ids => ids.map(id => ({ task: taskId, owner: agent, id }));
const retirePlan = resources => ({
  ...generation,
  task: taskId,
  owner: agent,
  allocation: 'volume',
  stop: 'confirmed',
  reachable: true,
  work: 'saved',
  resources,
});
for (const [mode, ...fields] of [
  ['empty'],
  ['removed'],
  ['legacy', 'session', 'generation', 'allocation'],
  ['main', null],
]) {
  cases['retire seal on replay ' + mode] = async ({ f, act, intent, native }) => {
    const plan = retirePlan(resourcesFor(mode === 'empty' ? [] : ['a', 'b']));
    let root = null,
      stopped,
      issued = 0;
    native.preservation = () => plan;
    native.lookup = (_, step) => (step ? true : root);
    native.retire = step => {
      if (step === 'stop') return stopped;
      equal(step, undefined);
      issued++;
    };
    const run = () => act(mode === 'main' ? { kind: 'retire' } : generation);
    const { helm: main } = await import(
      'data:text/javascript,' +
        encodeURIComponent(git('show', '39c7958cc7dfcb4222b6d948da24c14fe7137778:src/helm.mjs'))
    );
    f.host.open = (host, token) => main({ ...host, cut: crashAfterSave }, token);
    await rejects(run(), /restart/);
    delete f.host.open;
    deepEqual(intent().plan, plan);
    if (fields.length) {
      const original = f.book,
        survivor = f.path + '.b';
      put(survivor, 'unsaved');
      plan.resources.shift();
      native.lookup = native.retire = () => {
        issued++;
        return null;
      };
      for (const field of fields) {
        const book = structuredClone(original),
          [old] = book.rows[0].actions;
        if (field) {
          delete old.plan[field];
          put(f.path, book);
        }
        equal(await act(generation, 'fresh'), undefined);
        issued = 0;
        deepEqual(
          [intent('fresh')?.plan, await run(), issued, f.read(survivor), intent()],
          [plan, 'refused', 0, 'unsaved', old],
        );
      }
      return;
    }
    for (stopped of ['wrong', plan.generation]) equal(await run(), undefined);
    equal(issued, 1);
    for (root of ['cleaned', sha('wrong')]) equal(await run(), undefined);
    equal(intent().receipt, undefined);
  };
}
const lifecycle = {
  'exact Hull and check receipts land': [[{}, result, 1, 'landed']],
  'moved target requires fresh approval and conditional update': [
    [{ at: moved }],
    [{ fresh: true, race: previous }, 'refused', 1],
    [{ at: moved, fresh: true, action: 'fresh' }, refreshed, 2, 'landed'],
  ],
  'checker binding survives matching approval': [[{ declaration: { checker: artifact } }]],
  'candidate must match before Hull': [[{ declaration: { sha: previous }, moveHead: true }]],
  'candidate must match after Hull': [[{ moveHead: true }]],
  'result tree must match actual merge': [[{ result: moved }]],
  'symbolic result refuses': [[{ result: 'HEAD' }]],
  'same-task approval required to land': [[{ parent: 'task:other' }]],
  'stale gate refuses': [[{ gateSha: previous }]],
  'supplied receipt cannot hide positive growth': [
    [{ declaration: { positive: {} }, input: { hull: { ...hull, deltas: {} } } }],
  ],
  'supplied receipt cannot hide changed paths': [
    [{ declaration: { paths: [] }, input: { hull: { ...hull, paths: [] } } }],
  ],
  'label and commit note alone refuse': [
    [{ input: { review: undefined, label: 'approved', note: 'Hull-New: helm allow' } }],
  ],
  'interrupted landing stays unknown until receipt and target agree': [
    [{ lost: true }, null, 1],
    [{ action: 'second' }, null, 1],
    [{}, null, 1],
    [{ recover: true, observed: previous }, null, 1],
    [{ recover: true }, result, 1, 'landed'],
  ],
  'no-code close requires reviewed artifact hash': [undefined, hull.checker, artifact].map(hash => [
    { input: { kind: 'close', artifact: hash } },
    ...(hash === artifact ? [artifact, 0, 'closed'] : []),
  ]),
  'unknown retirement stop keeps files': [[{ ...retire, stop: 'unknown' }, null]],
  'retirement requires reachable commits and preserved work': [
    [{ ...retire, reachable: false }],
    [{ ...retire, work: 'dirty' }],
    [{ ...retire, work: 'saved' }, 'retired', 2],
  ],
  'execution-time stop becomes unknown after intent': [[{ ...retire, loseStop: true }, null]],
  'retire holds existing scratch with a foreign occupant': [[{ ...retire, occupied: true }]],
  'execution-time owner changes before second removal': [[{ ...retire, transfer: true }, 'refused', 1]],
};
for (const [name, trace] of entries(lifecycle))
  cases[name] = async ({ f, act, intent, native, t }) => {
    const [[first]] = trace;
    if (first.moveHead) {
      const { execFile } = childProcess;
      t.mock.method(childProcess, 'execFile', (bin, args, options, callback) =>
        execFile(bin, args, options, (error, stdout) => {
          if (bin === process.execPath) git('update-ref', 'HEAD', previous, result);
          callback(error, stdout);
        }),
      );
      syncBuiltinESMExports();
      t.after(() => unmock(t));
      t.after(() => git('update-ref', 'HEAD', result));
    }
    const declaration = first.input?.kind === 'close' ? proof : { ...landing, ...first.declaration },
      review = {
        ...approval,
        declaration,
        expected: previous,
        result: first.result ?? result,
        parent: first.parent ?? taskId,
        artifact,
      };
    await f.enroll(
      [
        { ...task, state: 'reviewed', declaration },
        ...(first.parent ? [{ ...task, id: first.parent, declaration }] : []),
        review,
      ],
      2,
    );
    await deniesTransition(f.write, 2, { ...f.row, state: 'landed' });
    const files = { owned: agent, next: agent, foreign: 'other', sibling: agent };
    let target = previous;
    for (const [step, receipt = 'refused', effects = 0, state = 'reviewed'] of trace) {
      target = step.at ?? target;
      const stop = () => (step.loseStop && f.row.actions?.length ? undefined : (step.stop ?? 'confirmed'));
      if (step.fresh) {
        const revision = f.rev;
        equal(await f.write(revision, { ...review, expected: target, result: refreshed }), revision + 1);
      }
      native.gate = sha => ({ sha: step.gateSha ?? sha, passed: ['unit'] });
      native.target = () => step.observed ?? target;
      native.lookup = () => (step.recover ? result : step.input?.kind === 'retire' ? null : undefined);
      const calls = [];
      native.preservation = () => ({
        ...retirePlan(
          entries(files).map(([id, owner]) => ({ id, owner, task: id === 'sibling' ? 'task:2' : taskId })),
        ),
        stop: stop(),
        reachable: step.reachable ?? true,
        work: step.work ?? 'clean',
      });
      const remove = resource => {
        if (step.occupied) {
          calls.push('custody');
          return false;
        }
        if (
          step.work === 'dirty' ||
          step.reachable === false ||
          stop() !== 'confirmed' ||
          files[resource.id] !== resource.owner ||
          resource.id === 'sibling'
        )
          return false;
        if (step.transfer) files.next = 'other';
        native.runs++;
        return delete files[resource.id];
      };
      native.retire = (verb, plan) => {
        calls.push(verb ?? 'release');
        if (verb === 'stop') return stop() === 'confirmed' ? plan.generation : undefined;
        if (verb === 'remove') return remove(plan);
        const owned = plan.resources.filter(item => item.task === plan.task && item.owner === plan.owner);
        return owned.every(remove) ? sha(plan) : 'refused';
      };
      native.effect = async effect => {
        target = step.race ?? target;
        if (target !== effect.expected) return 'refused';
        target = effect.result;
        return step.lost ? undefined : target;
      };
      const observed = await act({ kind: 'land', review: review.id, ...step.input }, step.action);
      deepEqual(observed, receipt === 'retired' ? sha(intent().plan) : (receipt ?? undefined));
      if (step.input?.kind === 'retire')
        deepEqual(
          calls,
          receipt === null ? ['stop'] : step.occupied ? ['stop', 'release', 'custody'] : ['stop', 'release'],
        );
      if (receipt === null) equal(f.row.actions[0].receipt, undefined);
      const owned = receipt === 'retired' ? [] : step.transfer ? ['next'] : ['owned', 'next'];
      deepEqual([f.row.state, native.runs, keys(files)], [state, effects, [...owned, 'foreign', 'sibling']]);
    }
  };
test('vendored Hull matches the pinned upstream bytes', () =>
  equal(hash(readFileSync(checker)), 'f6e7bd24cd49edeab5f99c72f60e4fabc5cb2d2015d27f4c2a9ead95077ff5d6'));
const roster = sha('offline roster'),
  put = (path, value) => writeFileSync(path, stringify(value));
const identity = path => {
    const { dev, ino } = lstatSync(path);
    return [dev, ino];
  },
  ownerPair = ({ project, lead }) => [project, lead],
  ownerKey = actor => stringify(ownerPair(actor));
const lead = { project: 'project', lead: 'lead', worker: agent, task: taskId, role: 'lead', subject: 'lead' };
const tag = ({ key, digest, grant }, value) => ({ key, digest, grant, value });
const unmock = t => {
  t.mock.restoreAll();
  t.mock.method(performance, 'now', Date.now);
  syncBuiltinESMExports();
};
const mockOnce = (t, method, fault) => {
  t.mock.method(fs, method, fault, { times: 1 });
  syncBuiltinESMExports();
};
function fixture(initial = [task]) {
  const root = mkdtempSync(repo + '/state-'),
    lock = root + '/helm.lock',
    leases = new Map(),
    owners = new Map();
  writeFileSync(lock, '');
  let version = 0;
  const host = {
    root,
    identity: identity(root),
    lock: identity(lock),
    owners,
    version: () => version,
    authenticate: token => leases.get(token),
    permits: () => true,
  };
  const slot = { boot: diskSample.boot, now: 1, sample: { ...diskSample } };
  host.disk = { root: diskSample.root, source: diskSample.source, read: () => slot };
  const archive = (
    policy = firstObservation.policy,
    judge = { model: sha('model'), policy: sha('rules') },
  ) => {
    const manifest = { roster, policy, judge },
      cut = sha(manifest),
      file = root + '/bootstrap-' + cut;
    put(file, manifest);
    return { manifest, cut, file };
  };
  let head;
  host.reservations = { root, identity: host.identity, lock: host.lock, current: () => head };
  const setHead = (policy, restriction) =>
    (head = {
      owners,
      roster,
      cut: archive(policy).cut,
      revision: sha([policy, restriction]),
      operator: 0,
      revert: null,
      coverage: 'healthy',
      queued: false,
      ...restriction,
    });
  const bookPath = actor => root + '/book-' + hash(ownerKey(actor)) + '.json';
  const path = bookPath(lead),
    read = (file = path) => parse(readFileSync(file));
  const bind = (patch = {}, opener = host) => {
    const token = Symbol();
    leases.set(token, { ...lead, ...patch });
    return {
      ...(host.open ?? helm)(opener, token),
      revoke: () =>
        (host.revoke ?? (run => run()))(() => {
          leases.delete(token);
          version++;
        }),
    };
  };
  const reopen = (patch, key = ownerKey(lead)) => ({
    ...host,
    owners: new Map(owners).set(key, { ...owners.get(key), ...patch }),
  });
  const offline = (
    rows = initial,
    revision = 1,
    actor = lead,
    binding = row => ({
      ...actor,
      task: row.parent ?? (row.kind === 'task' ? row.id : actor.task),
      approver: actor.subject,
    }),
    patch,
  ) => {
    const key = ownerKey(actor),
      cwd = actor.cwd ?? repo;
    const tasks = new Map(
      [
        ...rows.filter(row => row.kind === 'task').map(row => [row.id, row.owner]),
        [actor.task, actor.worker],
      ].map(([id, worker]) => [id, { worker, protocol: 'v1' }]),
    );
    owners.set(key, { cwd, aliases: new Map([[cwd, identity(cwd)]]), tasks, roster, cut: archive().cut });
    const offlineImport = () => ({
      revision,
      rows: rows.map(row => (row.revision === undefined ? { ...row, revision } : row)),
    });
    return reopen({ offlineImport, binding, ...patch }, key);
  };
  const enroll = (rows, revision, actor = lead, binding) =>
    bind(actor, offline(rows, revision, actor, binding)).read(actor.task);
  const write = (expected, row, patch) =>
    bind({ approval: sha([expected, row]), ...patch }).write(expected, row);
  const act = (input = { kind: 'work' }, action = 'action', patch) =>
    bind({ action, operation: input.kind, turn: 'turn', grant: action, ...patch }).act(
      patch?.task ?? taskId,
      action,
      input,
    );
  const stop = (reply, body, patch, opener) =>
    bind(
      {
        role: 'hook',
        subject: agent,
        protocol: 'v1',
        enrollment: 'legacy',
        turn: 'turn',
        reply: [reply, sha(body)],
        ...patch,
      },
      opener,
    ).stop(taskId, reply, body);
  const prepare = (input, request = null, patch, reservations = host.reservations) => {
    const actor = { ...lead, observation: sha(request), ...patch };
    const api = bind(actor, {
      ...reopen({ cut: archive(input.policy).cut }, ownerKey(actor)),
      reservations,
      observe: host.observe ?? ((_, __, _signal, head) => ({ revision: head?.revision, ...input })),
    });
    return () => api.check(actor.task, request);
  };
  const check = (input, request, patch) => {
    setHead(input.policy, input.restriction);
    return prepare(input, request, patch)();
  };
  return {
    host,
    slot,
    archive,
    enroll,
    offline,
    reopen,
    read,
    get book() {
      return read();
    },
    get row() {
      return read().rows[0];
    },
    get rev() {
      return read().revision;
    },
    get bytes() {
      return readFileSync(path, 'utf8');
    },
    path,
    bookPath,
    bind,
    write,
    act,
    stop,
    check,
    prepare,
    setHead,
  };
}
const enrolledFixture = async (rows, revision) => {
  const f = fixture(rows);
  await f.enroll(rows, revision);
  return f;
};
const approvedFixture = declaration =>
  enrolledFixture([
    { ...shadowTask, declaration },
    { ...approval, declaration },
  ]);
const ask = (f, request = req, input = firstObservation) => f.check(input, request);
const launch = async (f, ...args) => [(await ask(f, ...args)).reason, grants(f)];
for (const [name, span] of [
  ['seven_day', 604800],
  ['five_hour', 18000],
]) {
  for (const [offset, lag] of [
    [0, 1],
    [1, 1],
    [span, 1],
    [span + 1, 1],
    [691200, 0],
  ])
    checkTest(name + ' reset offset ' + offset, async () => {
      const f = await approvedFixture({ ...shadowTask.declaration, accounts: { [account]: [name] } });
      const patch = { starts_on_first_use: true, observed_at: 100, resets_at: 100 + offset };
      const input = emptyAt({ name, used: 5, patch }, 100 + lag);
      deepEqual(await launch(f, req, input), offset === span ? granted : ['unknown-window', 0]);
    });
}
// claude:work as sessionsation reported it on 2026-12-08 00:05 ET.
for (const [name, span, used] of [
  ['seven_day', 604800, 1],
  ['five_hour', 18000, 4],
])
  checkTest(name + ' captured fresh meter', async () => {
    const f = await approvedFixture({ ...shadowTask.declaration, accounts: { [account]: [name] } });
    const cycle_started_at = 1796698800,
      resets_at = cycle_started_at + span,
      { version } = f.host;
    const input = emptyAt(
      {
        name,
        used,
        patch: { observed_at: 1796706354, cycle_started_at, resets_at },
        pricing: { until: resets_at },
      },
      1796706383,
    );
    delete f.host.version;
    deepEqual(await launch(f, req, input), held);
    f.host.version = version;
    deepEqual(await launch(f, req, input), granted);
  });
checkTest(
  'a grant carries the level of its tier for the launch to apply; a tier without a row gets the restricted level',
  async () => {
    for (const tier of [1, 2, 3, undefined, 4, 'constructor', '__proto__'])
      deepEqual(
        (await ask(await approvedFixture({ ...shadowTask.declaration, tier }))).grants[0].level,
        {
          runAs: 'agent',
          directory: 'worktrees/NAME',
          writable: ['feedback/issues/ISSUE-NAME', 'cache/scratch/NAME', 'feedback/lead/inbox/NAME.txt'],
        },
        String(tier),
      );
  },
);
checkTest('p-1208-034315-24405 the running set prices the band', async () => {
  const declaration = { ...shadowTask.declaration, size: 7200, rateReview: { id: 'bound', rate: 1.2 } };
  const rows = [shadowTask, approval, otherTask, foreign].map(row => ({ ...row, declaration }));
  const t = 1796706399,
    live = [running('a', t)],
    x = ['x', , onOther];
  const input = (used, now = t, sessions, pricedAt, gross) => ({
    pricedAt,
    ...observe(now, sessions, sessions && [start(t)], {
      used,
      patch: { resets_at: 1797303600 },
      pricing: { gross, baseline: 1, until: 1796727600, edges: [7500, 13444, 3.397, 0, 0] },
    }),
  });
  const at = async (f, used = 1, to = [], ...rest) =>
    (await f.check(input(used, ...rest), request(...to), to[2])).reason;
  const f = await enrolledFixture(rows),
    g = await enrolledFixture(rows);
  deepEqual(
    [
      await at(f, 1, [], t, undefined, undefined, 2.92),
      await at(f),
      await at(f, 4),
      await at(f, 1, ['b']),
      await at(f, 1.9, x, t + 3600, live, t + 3300),
      await at(f, 1.9, x, t + 3600, live),
      await at(f, 2.5, x, t + 10800, live),
      await at(g),
      await at(g, 4, ['c', alternate]),
      await at(g, 1, x),
      (await g.check(dispositionAt(input(), g.row.shadow.grants[0], { kind: 'terminal' })),
      await at(g, 1, x)),
      await at(await enrolledFixture([...rows, { ...task, id: 'task:z', shadow: legacyShadow('z') }])),
    ],
    [
      'pacing',
      'admit',
      replayed,
      'admit',
      'pacing',
      'admit',
      'pacing',
      'admit',
      'admit',
      'pacing',
      'admit',
      unknownPolicy,
    ],
  );
});
const planHead = position => ({ writer: 'protected LEAD', position });
const review = hash('review'),
  findings = [
    [review, 0],
    [review, 1],
  ];
const changesSeal = ['plan', 'D', artifact, 'R', review, 'CHANGES', findings];
const rulings = findings.map((_, i) => [sha(i), lead.subject]);
const changesPlan = { seal: changesSeal, head: planHead(artifact), rulings };
async function planFixture(plan, { brief = 'build brief', id = taskId, scope } = {}) {
  const { seal, rulings } = plan ?? changesPlan;
  scope ??= sha([[...ownerPair(lead), id], hash(brief), seal, rulings.map(([position]) => position)]);
  const f = await approvedFixture({ ...shadowTask.declaration, scope });
  f.host.reservations.planHead = () => changesPlan.head;
  const request = { ...req, brief, scope },
    input = { ...firstObservation, source: { ...source, plan } };
  const check = (dispatch = request) => f.check(input, dispatch);
  const denied = async (count = 0, dispatch) => {
    const { reason, grants: response = [] } = await check(dispatch);
    deepEqual([reason, response, grants(f)], ['plan-evidence', [], count]);
  };
  return { f, request, check, denied };
}
const revisedFinding = finding => ({ seal: changesSeal.with(6, findings.with(1, finding)) });
for (const [name, patch] of [
  ['unavailable seal'],
  ['empty coverage', { rulings: [] }],
  ['partial', { rulings: rulings.slice(0, 1) }],
  ['duplicate', { rulings: rulings.with(1, rulings[0]) }],
  ['review digest', revisedFinding([artifact, 1])],
  ['finding ordinal', revisedFinding([review, 2])],
  ['ruling author', { rulings: rulings.with(1, rulings[1].with(1, 'reviewer')) }],
])
  checkTest('sealed plan ' + name, async () => {
    const { denied } = await planFixture(patch && { ...changesPlan, ...patch });
    await denied();
  });
checkTest('sealed plan task', async () => {
  const { denied } = await planFixture(changesPlan, { id: otherId });
  await denied();
});
const historicalPath = process.env.HELM_PLAN_RECEIPT;
if (historicalPath)
  checkTest('sealed plan historical APPROVE', async () => {
    const historical = parse(readFileSync(historicalPath));
    const { f, check } = await planFixture(
      { ...changesPlan, seal: historical.seal, rulings: [] },
      { brief: readFileSync(historical.brief, 'utf8') },
    );
    deepEqual(
      [(await check()).reason, hash(f.row.shadow.grants[0].intent.brief)],
      ['admit', historical.digest],
    );
  });
checkTest('sealed plan CHANGES writer and isolated dispatch', async () => {
  const plan = { ...changesPlan },
    { f, request, check, denied } = await planFixture(plan);
  const pending = { ...request, id: 'legacy' };
  deepEqual(await launch(f, pending), granted);
  await denied(1, { ...request, brief: request.brief + '\n' });
  f.host.reservations.planHead = () => {
    throw Error('head lost');
  };
  await denied(1);
  const trace = [];
  let file,
    writer,
    identity = 'reviewer';
  const replaceRuling = () => Object.assign(plan, { head: planHead(sha('HOLD')), rulings: [] });
  f.host.reservations.planHead = () => {
    equal(flock(f), 1);
    trace.push('head');
    if (file) {
      equal(flock(f, file.fd), 1);
      writer = withDiskLock(
        f,
        () => {
          equal(grants(f), 2);
          replaceRuling();
        },
        file,
      );
    }
    return { ...plan.head, writer: identity };
  };
  f.host.cut = (_, step) => trace.push(step);
  const saved = f.bytes;
  await denied(1, pending);
  identity = plan.head.writer;
  deepEqual([(await check(pending)).reason, trace.splice(0), f.bytes], [replayed, ['head', 'head'], saved]);
  f.host.beforeWrite = () => withDiskLock(f, replaceRuling);
  await denied(1);
  delete f.host.beforeWrite;
  await withDiskLock(f, () => Object.assign(plan, { head: planHead(sha('unrelated')), rulings }));
  trace.length = 0;
  file = await fs.promises.open(lockPath(f));
  const result = await check();
  await writer;
  deepEqual(
    [trace, result.reason, result.grants.map(({ id }) => id), f.row.shadow.grants.map(({ id }) => id)],
    [order.toSpliced(2, 0, 'head'), 'admit', [request.id], ['legacy', request.id]],
  );
  for (const id of [request.id, 'next']) await denied(2, { ...request, id });
});
const held = [unknownDisk, 0],
  contended = ['unknown-book', 0],
  overdue = ['unknown-deadline', 0],
  granted = ['admit', 1],
  refused = [overCap, 0];
const diskTest = (name, prove) => {
  cases['H6 disk ' + name] = ({ f, t }) => prove(f, t);
};
const lockPath = f => f.host.root + '/helm.lock';
const flock = (f, fd, path = lockPath(f)) =>
  childProcess.spawnSync('flock', fd === undefined ? ['-n', path, 'true'] : ['-n', '3'], {
    stdio: ['ignore', 'ignore', 'ignore', fd ?? 'ignore'],
  }).status;
async function withDiskLock(f, run, pending) {
  const file = pending?.fd === undefined ? await fs.promises.open(pending ?? lockPath(f)) : pending;
  const { fd } = file,
    timer = setTimeout(() => void file.close(), 800);
  try {
    equal(
      file === pending
        ? await new Promise(resolve =>
            childProcess
              .spawn('flock', ['3'], { stdio: ['ignore', 'ignore', 'ignore', fd] })
              .once('exit', resolve),
          )
        : flock(f, fd),
      0,
    );
    return await run();
  } finally {
    clearTimeout(timer);
    await file.close();
  }
}

diskTest('cleanup and refill', async f => {
  const { slot, host } = f;
  slot.sample.bytes = high;
  deepEqual(await launch(f), refused);
  await withDiskLock(f, () => {
    slot.sample = null;
  });
  deepEqual(await Promise.all([launch(f), launch(f)]), [held, held]);
  slot.sample = diskSample;
  host.beforeWrite = () =>
    withDiskLock(f, () => {
      slot.sample = null;
    });
  deepEqual(await launch(f), held);
  delete host.beforeWrite;
  slot.sample = { ...diskSample, bytes: low };
  deepEqual(await launch(f), granted);
});

diskTest('adapter faults', async f => {
  const { disk } = f.host,
    fail = () => {
      throw Error('disk');
    };
  let wakes = 0;
  disk.read = fail;
  const wake = () => {
    wakes++;
    fail();
  };
  for (disk.refresh of [wake, async () => wake()]) {
    deepEqual(await launch(f), held);
    await drain();
  }
  equal(wakes, 2);
});

for (const sample of [null, diskSample])
  diskTest('contended ' + Boolean(sample), async f => {
    f.slot.sample = sample;
    await withDiskLock(f, async () => {
      const start = performance.now();
      deepEqual(await launch(f), contended);
      equal(performance.now() - start <= 500, true);
    });
    equal(flock(f), 0);
    f.slot.sample = diskSample;
    deepEqual(await launch(f), granted);
  });

diskTest('lock window opens at the hold', async (f, t) => {
  for (const [owner, key, expected] of [
    [f.host, 'version', overdue],
    [f.host.disk, 'read', overdue],
    [childProcess, 'spawn', granted],
  ]) {
    const real = owner[key];
    t.mock.method(owner, key, (...args) => {
      t.mock.timers.tick(23);
      return real(...args);
    });
    syncBuiltinESMExports();
    try {
      deepEqual(await launch(f), expected);
    } finally {
      unmock(t);
    }
  }
});

for (const hook of ['observe', 'beforeWrite', 'authenticate'])
  diskTest('bounded ' + hook, async (f, t) => {
    const { host } = f,
      auth = host.authenticate,
      late = Promise.withResolvers(),
      timers = t.mock.timers;
    let calls = 0,
      signal;
    const stall = (value, active) => {
      if (!active) return value;
      signal = active;
      timers.tick(500);
      return late.promise.then(() => value);
    };
    host[hook] =
      hook === 'observe'
        ? async (_, __, signal, head) => {
            const sample = { ...firstObservation, revision: head.revision };
            if (calls++) return sample;
            deepEqual([flock(f), (await f.bind().read(taskId)).id], [0, taskId]);
            return stall(sample, signal);
          }
        : hook === 'beforeWrite'
          ? signal => stall(undefined, signal)
          : (token, active) => {
              const value = auth(token);
              if (!calls++) return value;
              equal(flock(f), 0);
              return stall(value, active);
            };
    const start = Date.now();
    deepEqual([await launch(f), Date.now() - start, signal?.aborted], [overdue, 500, true]);
    equal(flock(f), 0);
    if (hook === 'observe') {
      deepEqual([await launch(f, nextRequest), calls], [held, 1]);
      equal(flock(f, undefined, host.root + '/observe.lock'), 1);
      deepEqual(await launch(await approvedFixture(shadowTask.declaration)), granted);
    }
    late.resolve();
    await drain();
    equal(grants(f), 0);
    if (hook === 'observe')
      deepEqual(
        [await launch(f, nextRequest), calls, f.row.shadow.grants[0].id],
        [granted, 2, nextRequest.id],
      );
  });

diskTest('invalid calls and rotation', async (f, t) => {
  const reader = f.bind({ observation: sha(req) }),
    bytes = f.bytes;
  await withDiskLock(f, async () => {
    const spawn = t.mock.method(childProcess, 'spawn', () => {
      throw Error('attempted lock');
    });
    syncBuiltinESMExports();
    try {
      await denied(reader.check('task:other', req));
      await rejects(reader.write(f.rev, { id: 'bad', kind: 'promise' }), /invalid record identity/);
      equal(spawn.mock.callCount(), 0);
    } finally {
      unmock(t);
    }
  });
  const { openSync, closeSync, readlinkSync } = fs;
  let planted;
  t.mock.method(fs, 'openSync', (path, ...args) => {
    if (path.endsWith('.tmp')) {
      planted = f.host.root + '/' + path.split('/').at(-1);
      fs.symlinkSync(f.path, path);
    }
    return openSync(path, ...args);
  });
  syncBuiltinESMExports();
  try {
    await rejects(reader.write(f.rev, question), { code: 'EEXIST' });
  } finally {
    unmock(t);
    rmSync(planted);
  }
  const lock = f.host.root + '/helm.lock',
    alias = lock + '.alias';
  f.host.cut = (_, step) => {
    if (step === 'file-sync') fs.linkSync(lock, alias);
  };
  try {
    await rejects(reader.write(f.rev, question), /host lock replaced/);
  } finally {
    delete f.host.cut;
    rmSync(alias);
  }
  t.mock.method(fs, 'closeSync', fd => {
    const root = readlinkSync('/proc/self/fd/' + fd) === f.host.root;
    closeSync(fd);
    if (root) t.mock.timers.setTime(Date.now() + 500);
  });
  syncBuiltinESMExports();
  try {
    await rejects(reader.read(taskId), /deadline expired; retry/);
  } finally {
    unmock(t);
  }
  f.host.owners.get(ownerKey(lead)).tasks.delete(taskId);
  f.bind().revoke();
  await denied(reader.read(taskId));
  equal(f.bytes, bytes);
});
diskTest('promise deadline and recurring close', async (f, { mock: { timers } }) => {
  const bytes = f.bytes,
    promise = { id: promiseId, kind: 'promise', state: 'open', every: 10, deadline: 10 },
    seen = [];
  const write = () => f.write(f.rev, promise);
  f.host.trace = (...entry) => seen.push(entry);
  await withDiskLock(f, () => rejects(write(), /book busy; retry/));
  f.host.beforeWrite = () => timers.tick(300);
  await rejects(write(), /deadline expired; retry/);
  equal(f.bytes, bytes);
  delete f.host.beforeWrite;
  await write();
  equal(f.book.rows.filter(row => row.id === promiseId).length, 1);
  const close = f.bind({ now: 21 }),
    closed = { ...promise, state: 'closed' },
    next = 'promise:next';
  await rejects(close.write(f.rev, closed), /invalid recurrence/);
  f.host.cut = (_, step) => step === 'rename' && timers.tick(300);
  const revision = await close.write(f.rev, closed, next);
  deepEqual(
    f.book.rows.slice(-2).map(row => [row.id, row.state, row.deadline, row.revision]),
    [
      [promiseId, 'closed', 10, revision],
      [next, 'open', 30, revision],
    ],
  );
  deepEqual(
    seen,
    [
      { disposition: 'book busy', late: false, elapsed: 0 },
      { disposition: 'deadline expired', late: true, elapsed: 300 },
      { late: true, elapsed: 300 },
    ].map(trace => ['write', trace]),
  );
});
const otherId = 'task:other',
  otherTask = { ...shadowTask, id: otherId },
  foreign = { ...approval, parent: otherId },
  onOther = { task: otherId };
checkTest('same-task approval required to admit', async t => {
  const original = await enrolledFixture([shadowTask, otherTask]),
    f = fixture();
  deepEqual(
    [
      await original.write(1, foreign).catch(error => error.message),
      await original.write(1, foreign, onOther),
    ],
    ['scope unavailable', 2],
  );
  const certified = original.book;
  await f.enroll(certified.rows, certified.revision);
  deepEqual(f.book, certified);
  const b = f.bind(onOther),
    signed = { ...foreign, revision: 2, approver: lead.subject };
  deepEqual([await b.read(approvalId), await f.bind().read(approvalId)], [signed, undefined]);
  const native = (f.host.native = t.mock.fn()),
    result = await ask(f);
  deepEqual([result.reason, result.grants, native.mock.callCount()], ['scope', [], 0]);
  deepEqual(await b.read(approvalId), signed);
});
checkTest('legacy import refuses an orphan and uncertified evidence before publication', async () => {
  for (const row of [foreign, { ...question, parent: otherId }, approval]) {
    const f = fixture();
    await rejects(
      f.enroll([shadowTask, row], 1, lead, child => ({ ...lead, task: child.parent ?? taskId })),
      /unverified legacy owner|unverified legacy approval/,
    );
    throws(f.read, { code: 'ENOENT' });
  }
  const hold = 'awaiting copy review',
    note = 'copy reviewed';
  const f = await enrolledFixture([task, { ...question, hold }]);
  const readQuestion = () => f.bind().read(questionId);
  equal((await readQuestion()).hold, hold);
  equal(await f.write(1, { ...question, note }, worker), 2);
  const edited = await readQuestion();
  deepEqual([edited.note, edited.hold], [note, hold]);
});
checkTest('native authorization before replay', async () => {
  const f = fixture(),
    input = { kind: 'work' },
    action = 'work';
  const { bind, check, write, enroll, read, path, host } = f;
  const act = actor => f.act(input, action, actor);
  const proofApproval = { ...approval, declaration: proof };
  const b = { lead: 'other', subject: 'other', worker: 'second' },
    project = { project: 'other-project', cwd: repo + '/clone' };
  git('clone', '-q', '--no-hardlinks', '--no-checkout', repo, project.cwd);
  const peerProject = { ...lead, ...project };
  const replay = { role: 'replay', subject: 'scheduler', issuer: lead.subject };
  const runs = [],
    lookups = [];
  let lookup = () => undefined;
  host.native = () => ({
    submitOnce: binding => {
      runs.push(binding);
      return tag(binding, runs.length === 1 ? undefined : 'other receipt');
    },
    lookup: binding => {
      lookups.push(binding);
      return lookup(binding);
    },
  });
  await enroll();
  const first = bind({ action, operation: input.kind, turn: 'turn', grant: action }),
    before = f.rev;
  equal(await first.write(before, question), before + 1);
  equal(await act(), undefined);
  await denied(act({ ...b, ...replay }));
  const other = { ...lead, ...b },
    otherPath = f.bookPath(other);
  await enroll([], 0, other);
  equal(await bind(other).read(questionId), undefined);
  await write(0, { ...shadowTask, owner: other.worker }, other);
  const saved = f.bytes;
  for (const [row, patch] of [
    [{ ...question, parent: otherId }, worker],
    [foreign],
    [task, worker],
    [{ ...task, id: 'task:2' }],
    [{ ...task, owner: 'other' }],
    [{ ...task, parent: taskId }],
    [{ ...question, owner: 'other' }],
  ])
    await denied(write(f.rev, row, patch));
  for (const [row, patch] of [
    [proofApproval, worker],
    [approval],
    [proofApproval, { approval: 'x' }],
    [question, { role: 'reviewer' }],
  ])
    await rejects(write(f.rev, row, patch), /bound signer/);
  await denied(f.act({ kind: 'retire' }, 'retire', worker));
  await check(firstObservation, null, { ...b, role: 'scheduler' });
  equal((await check(firstObservation)).reason, 'unknown-size');
  const observing = observe => bind({ observation: sha(null) }, { ...host, observe });
  const observer = observing(() => (observer.revoke(), firstObservation));
  await denied(observer.check(taskId, null));
  for (const patch of [{ role: 'scheduler' }, { observation: 'x' }])
    await denied(check(firstObservation, req, patch));
  await denied(observing(() => firstObservation).check(questionId, null));
  const foreignBook = read(otherPath),
    registered = host.owners.get(ownerKey(lead));
  for (const cwd of ['linked-a', 'linked-b'].map(name => repo + '/' + name)) {
    git('worktree', 'add', '-q', '--detach', cwd);
    equal(git('-C', cwd, 'rev-parse', '--path-format=absolute', '--git-common-dir'), repo + '/.git');
    registered.aliases.set(cwd, identity(cwd));
    deepEqual(
      await bind({ cwd }).read(questionId),
      f.book.rows.find(row => row.id === questionId),
    );
    await denied(check(firstObservation, null, { ...b, cwd, role: 'scheduler' }));
  }
  const register = key => bind({}, f.reopen(registered, key));
  for (const owner of [
    [...ownerPair(lead), 'unused'],
    [lead.project, null],
  ])
    throws(() => register(stringify(owner)), /invalid owner registration/);
  throws(() => register(ownerKey(peerProject)), /ambiguous project registration/);
  deepEqual([runs.length, lookups.length, f.bytes, read(otherPath)], [1, 0, saved, foreignBook]);
  equal(await act(b), 'other receipt');
  await enroll([task], 1, peerProject);
  equal(await act(project), 'other receipt');
  deepEqual(
    runs.map(run => run.key),
    [lead, other, peerProject].map(actor => [...ownerPair(actor), taskId, 'act', action]),
  );
  for (lookup of [
    () => tag(runs[1], 'foreign receipt'),
    binding => tag({ ...binding, key: [...binding.key, 'step'] }, 'wrong step'),
  ])
    equal(await act(), undefined);
  lookup = binding => tag(binding, null);
  host.permits = () => false;
  await denied(act());
  lookup = binding => tag(binding, 'scoped receipt');
  equal(await act(replay), 'scoped receipt');
  const settled = f.bytes,
    counts = [runs.length, lookups.length];
  for (const patch of [
    { ...replay, issuer: 'other' },
    { turn: 'other' },
    { operation: 'land' },
    { grant: 'other' },
    { legacy: 'old' },
    worker,
    { ...b, ...replay },
    onOther,
    { cwd: '/' },
    { action: 'other' },
  ])
    await denied(act(patch));
  equal(await act(replay), 'scoped receipt');
  first.revoke();
  for (const retry of [() => first.read(questionId), () => first.act(taskId, action, input)])
    await denied(retry);
  deepEqual(
    [f.rev, read(otherPath).revision, runs.length, lookups.length, f.bytes],
    [4, 4, ...counts, settled],
  );
  const readFailure = error => rejects(bind().read(taskId), error);
  for (const [file, error] of [
    [path, /unverified file/],
    [host.root + '/helm.lock', /host lock replaced/],
  ]) {
    const alias = file + '.alias',
      saved = file + '.saved';
    fs.linkSync(file, alias);
    await readFailure(error);
    fs.unlinkSync(alias);
    fs.renameSync(file, saved);
    await readFailure({ code: 'ENOENT' });
    fs.symlinkSync(saved, file);
    await readFailure({ code: 'ELOOP' });
    fs.unlinkSync(file);
    fs.renameSync(saved, file);
  }
});
checkTest('legacy action uses only a certified original namespace', async () => {
  const f = fixture(),
    input = { kind: 'work' },
    old = { id: 'old', digest: sha(input), input };
  const grant = [lead.subject, agent, 'work', 'turn', 'old', 'original-key'];
  await f.enroll([{ ...task, actions: [old] }], 8, lead, () => ({ ...lead, action: () => grant }));
  const before = f.bytes,
    lookups = [];
  f.host.native = () => ({
    lookup: binding => {
      lookups.push(binding);
      return tag(binding, 'recovered');
    },
  });
  for (const legacy of [undefined, 'rebound']) await denied(f.act(input, 'old', { legacy }));
  deepEqual([lookups, f.bytes], [[], before]);
  equal(await f.act(input, 'old', { legacy: grant.at(-1) }), 'recovered');
  deepEqual([lookups[0].grant, f.rev], [grant, 9]);
  const held = await enrolledFixture([{ ...task, actions: [old] }], 8);
  held.host.native = () => {
    throw Error('unknown old namespace reached native');
  };
  equal(await held.act(input, 'old'), undefined);
  deepEqual(held.row.actions, [{ ...old, grant: null }]);
});
const cached = { ...resultHold, correction: null },
  order = ['write', 'file-sync', 'rename', 'directory-sync'];
const cuts = [
  ['write', false],
  ['file-sync', false],
  ['rename', false],
  ['rename', true],
  ['directory-sync', true],
  ['failed-sync', true],
];
for (const [name, expected, deadline] of [
  ['expiry', held],
  ['high', refused],
  ['default', overdue, 500],
  ['inherited', overdue, 10],
  ['late', granted, 500],
])
  diskTest('cut ' + name, async (f, t) => {
    const { slot, host } = f,
      late = name === 'late';
    const { timers } = t.mock;
    if (deadline < 500) host.checkDeadline = () => deadline;
    host.cut = (_, step) => {
      if (step !== (late ? 'rename' : 'file-sync')) return;
      if (name === 'expiry') slot.now = 180;
      if (name === 'high') slot.sample.bytes = high;
      if (deadline) timers.setTime(deadline);
      if (late) deepEqual([flock(f), grants(f)], [0, 1]);
    };
    const { reason, trace } = await ask(f);
    deepEqual(
      [[reason, grants(f)], trace, fs.readdirSync(host.root).some(name => name.endsWith('.tmp'))],
      [expected, late ? { late } : undefined, false],
    );
    if (deadline) equal(Date.now(), deadline);
    if (late) {
      delete host.cut;
      await withDiskLock(f, () => {
        slot.sample = null;
      });
      deepEqual(
        [await launch(f), await launch(f, nextRequest)],
        [
          [replayed, 1],
          [unknownDisk, 1],
        ],
      );
    }
  });
const fsyncError = 'fsync failed';
const failSync = (fd, callback) => {
  equal(fs.fstatSync(fd).isDirectory(), true);
  callback(Error(fsyncError));
};
async function recovery(t, f, run, { old, next, result, replay = result, phases = cuts }) {
  const { path } = f,
    restore = () => (old === undefined ? rmSync(path, { force: true }) : writeFileSync(path, old));
  const read = () => (fs.existsSync(path) ? f.bytes : undefined);
  for (const [phase, survives] of phases) {
    restore();
    const calls = [],
      syncFails = phase === 'failed-sync';
    f.host.cut = (file, step) => {
      equal(file, path);
      calls.push(step);
      if (syncFails && step === 'rename') mockOnce(t, 'fsync', failSync);
      if (step === phase) throw Error('writer lost');
    };
    try {
      if (syncFails)
        deepEqual(
          await run(),
          result?.reason === 'admit' ? { ...result, trace: { late: false, syncError: fsyncError } } : result,
        );
      else await rejects(run(), /writer lost/);
    } finally {
      unmock(t);
    }
    const steps = order.slice(0, order.indexOf(syncFails ? 'rename' : phase) + 1);
    deepEqual([calls, read()], [steps, steps.includes('rename') ? next : old]);
    if (phase === 'rename' && !survives) restore();
    let commits = 0;
    f.host.cut = (_, step) => {
      if (step === 'directory-sync') commits++;
    };
    deepEqual([await run(), await run()], [survives ? replay : result, replay]);
    deepEqual([read(), commits], [next, Number(!survives)]);
  }
}
for (const request of [null, req])
  diskTest('failed sync ' + (request ? 'grant' : 'observation'), async (f, t) => {
    const run = () => ask(f, request),
      old = f.bytes;
    const result = await run(),
      next = f.bytes,
      replay = await run();
    await recovery(t, f, run, { old, next, result, replay, phases: [cuts.at(-1)] });
  });
for (const [name, prove] of entries(cases))
  checkTest(name, async t => {
    const admission = Object.hasOwn(traces, name) || name.startsWith('H6 disk ');
    const f = fixture([admission ? shadowTask : task]);
    const intent = (id = 'action') => f.row.actions.find(action => action.id === id);
    const native = {
      runs: 0,
      lookup: () => undefined,
      async run(id, input) {
        const saved = intent(id);
        deepEqual([input, saved.digest], [saved.plan ?? saved.input, sha(saved.input)]);
        native.runs++;
        return native.effect?.(input);
      },
    };
    f.host.native = () => ({
      ...fromEntries(
        ['target', 'gate', 'preservation'].map(method => [
          method,
          async (binding, ...args) => tag(binding, await native[method](...args.slice(0, -1))),
        ]),
      ),
      lookup: async binding => tag(binding, await native.lookup(...binding.key.slice(4))),
      submitOnce: async (binding, plan) =>
        tag(
          binding,
          await (binding.key[5] || plan.kind === 'retire'
            ? native.retire(binding.key[5], plan)
            : native.run(binding.key[4], plan)),
        ),
    });
    if (!Object.hasOwn(lifecycle, name)) await f.enroll();
    if (admission) await f.write(1, approval);
    await prove({
      f,
      act: f.act,
      candidates: () => f.book.rows.filter(row => row.kind === 'incident'),
      intent,
      native,
      t,
    });
  });

async function queuedWrite(host, run) {
  const entered = Promise.withResolvers(),
    release = Promise.withResolvers();
  host.beforeWrite = () => {
    entered.resolve();
    return release.promise;
  };
  const call = run();
  await Promise.race([entered.promise, call]);
  return () => {
    release.resolve();
    return call;
  };
}
function checkedStop(f, row, reply = 'reply', judge, turn = 'first') {
  const { cut, manifest, file } = f.archive(undefined, judge),
    body = 'HOLD until review.';
  const evidence = {
    project: lead.project,
    lead: lead.lead,
    task: taskId,
    reply,
    issuer: agent,
    config: cut,
    ...manifest.judge,
    turn,
    digest: sha(body),
    records: [[taskId, row.revision, sha(row)]],
    receipts: ['a', 'b', 'c'].map(sha),
  };
  const stop = (text = body, patch, opener) =>
    f.stop(
      reply,
      text,
      { enrollment: 'shadow', grant: evidence.turn, turn: evidence.turn, cut, roster, ...patch },
      opener,
    );
  return { cut, manifest, file, reply, body, evidence, stop };
}
for (const mixed of [false, true])
  checkTest(
    mixed
      ? 'mixed archived configurations hold the exact parent book and both Stop retries'
      : 'exact parent Stop and charges survive interrupted owner import',
    async t => {
      const shadow = {
        at: 100,
        cursor: 0,
        completed: 0,
        owned: { legacy: { account, after: 0, at: 99, remaining: 100 } },
      };
      let legacy = { revision: 1, rows: [{ ...shadowTask, shadow, revision: 1 }] },
        delivery;
      const f = fixture(),
        { bind } = f,
        replies = mixed
          ? ['first', 'second'].map(reply =>
              checkedStop(f, legacy.rows[0], reply, { model: sha(reply), policy: sha('rules') }),
            )
          : [checkedStop(f, legacy.rows[0])];
      const [
        {
          body,
          stop,
          evidence: { turn: grant },
        },
      ] = replies;
      const { helm: previous } = await import(
        'data:text/javascript,' +
          encodeURIComponent(git('show', '2e2ca964a112cf3681ce4837af85576ed3b94627:src/helm.mjs'))
      );
      const prior = previous(
        {
          read: () => legacy,
          write: (_, book) => {
            legacy = book;
          },
        },
        f.path + '.parent',
        { checkedReply: () => delivery.evidence },
      );
      for (const expected of [resultHold, cached])
        for (delivery of replies) deepEqual(await prior.stop(taskId, delivery.reply, body), expected);
      const [row, capture] = legacy.rows,
        [judgment] = row.judgments;
      deepEqual(
        [legacy.revision, ...row.judgments.map(entry => entry.grant)],
        [1 + replies.length, ...replies.map(() => undefined)],
      );
      const offline = (certified, patch) =>
        f.offline(
          legacy.rows,
          legacy.revision,
          lead,
          record => ({
            ...lead,
            task: record.parent ?? record.id,
            judgment: entry =>
              certified && row.judgments.some(item => sha(entry) === sha(item)) ? grant : undefined,
          }),
          patch,
        );
      const enroll = certified => bind(lead, offline(certified)).read(taskId);
      f.host.checkedReply = actor => replies.find(entry => entry.reply === actor.reply[0])?.evidence;
      if (mixed) {
        const source = offline(true, { history: new Map(replies.map(entry => [entry.cut, roster])) });
        await rejects(bind(lead, source).read(taskId), /legacy book held/);
        for (const entry of replies) deepEqual(await entry.stop(body, {}, source), cached);
        await denied(stop(body, { grant: 'rebound' }, source));
      } else {
        const imported = { ...row, judgments: [{ ...judgment, grant }] },
          next = stringify({ owner: ownerPair(lead), revision: 2, rows: [imported, capture] });
        await recovery(t, f, () => enroll(true), { next, result: imported });
        deepEqual([await bind().read(taskId), await stop(), await stop()], [imported, cached, cached]);
        await denied(stop(body, { grant: 'rebound' }));
        equal(f.bytes, next);
        rmSync(f.path);
        await rejects(enroll(false), /unverified legacy judgment/);
      }
      throws(f.read, { code: 'ENOENT' });
    },
  );
checkTest('shadow Stop commits checked capture and intent once', async t => {
  const f = await enrolledFixture();
  const old = f.bytes,
    { body, reply, cut, manifest, file, evidence, stop } = checkedStop(f, f.row),
    unbound = /unbound shadow reply/;
  let commits = 0;
  await rejects(stop(), unbound);
  equal(f.bytes, old);
  f.host.checkedReply = actor => ({ ...evidence, turn: actor.turn, digest: actor.reply[1] });
  await rejects(stop(body, { cut: undefined }), /unbound bootstrap/);
  await rejects(stop(body, { protocol: 'other' }), unbound);
  const identical = await queuedWrite(f.host, stop),
    rebound = await queuedWrite(f.host, () => stop(body, { grant: 'other' }));
  delete f.host.beforeWrite;
  let reads = 0,
    pair;
  const drifting = {
    ...f.host,
    checkedReply: () => (reads++ ? { ...evidence, receipts: [...evidence.receipts].reverse() } : evidence),
  };
  await withDiskLock(f, async () => {
    pair = Promise.all([stop(), stop()]);
    await Promise.race([pair, rejects(stop(body, {}, drifting), /Stop binding changed/)]);
    equal(f.bytes, old);
  });
  const results = await pair;
  deepEqual(
    results.sort((a, b) => Number(!a.correction) - Number(!b.correction)),
    [resultHold, cached],
  );
  deepEqual(await identical(), cached);
  await denied(rebound());
  const next = f.bytes,
    {
      revision: capturedRevision,
      rows: [held, capture],
    } = f.book;
  const key = turn => [...ownerPair(lead), taskId, 'judge', turn, reply];
  const intent = {
    key: key(evidence.turn),
    grant: evidence.turn,
    digest: sha(body),
    proof: structuredClone(evidence),
    reply: body,
    result: resultHold,
  };
  deepEqual(held, { ...parse(old).rows[0], revision: 2, hold: 'HOLD', judgments: [intent] });
  deepEqual(
    [capturedRevision, capture.revision, capture.kind, capture.state, capture.index, capture.span],
    [2, 2, 'incident', 'unresolved', 0, body],
  );
  await recovery(t, f, stop, { old, next, result: resultHold, replay: cached });
  f.host.cut = (_, step) => {
    if (step === 'directory-sync') commits++;
  };
  await rejects(stop('Changed'), /reply changed/);
  await denied(stop(body, { grant: 'other' }));
  for (const [record, field, message] of [
    ...keys(evidence.receipts).map(index => [evidence.receipts, index, /evidence changed/]),
    ...['config', 'model', 'policy', 'issuer'].map(field => [evidence, field, unbound]),
  ]) {
    const original = record[field];
    record[field] = sha('rebound');
    await rejects(stop(), message);
    record[field] = original;
  }
  put(file, { ...manifest, judge: { ...manifest.judge, model: sha('replacement') } });
  await rejects(stop(), /bootstrap digest changed/);
  put(file, manifest);
  const replacement = f.archive(manifest.policy, { ...manifest.judge, model: sha('new model') }),
    recut = { cut: replacement.cut };
  await rejects(stop(body, recut), /unbound bootstrap/);
  const reopened = f.reopen({ cut: replacement.cut, history: new Map([[cut, roster]]) });
  deepEqual([await stop(body, {}, reopened), commits, f.bytes], [cached, 0, next]);
  Object.assign(evidence, replacement.manifest.judge, { config: replacement.cut });
  await rejects(stop(body, recut, reopened), /judge binding changed/);
  evidence.turn = 'second';
  deepEqual(await stop(body, recut, reopened), resultHold);
  const { revision, rows } = f.book,
    judgments = rows[0].judgments;
  deepEqual(
    [commits, revision, rows.filter(row => row.kind === 'incident').length, judgments.length],
    [1, 3, 2, 2],
  );
  deepEqual([judgments[0], judgments[1].key], [intent, key('second')]);
});
const unavailable = { unavailable: true };
const outcome = (entry, complete) => ({ config: entry.cut, ...entry.manifest.judge, complete });
async function queueJudge(f, turn, judge) {
  const x = checkedStop(f, f.row, 'reply', judge, turn),
    host = f.reopen({ cut: x.cut });
  deepEqual(
    await x.stop(undefined, {}, { ...host, cut: undefined, checkedReply: () => x.evidence }),
    resultHold,
  );
  const bind = (patch, opener = host) =>
    f.bind(
      {
        role: 'replay',
        subject: 'scheduler',
        issuer: agent,
        operation: 'judge',
        cut: x.cut,
        roster,
        turn,
        grant: turn,
        reply: [x.reply, sha(x.body)],
        ...patch,
      },
      { ...f.host, owners: opener.owners },
    );
  return { ...x, bind, judge: (...args) => bind(...args).judge(taskId, x.reply) };
}
checkTest('judge recovers uncertainty and settles the archived cut', async () => {
  const f = await enrolledFixture(),
    { host } = f,
    started = Promise.withResolvers(),
    proceed = Promise.withResolvers();
  const a = await queueJudge(f, 'first'),
    value = outcome(a, false);
  const [initial] = f.row.judgments,
    { key, grant } = initial,
    lookups = [],
    submissions = [],
    cuts = ['directory-sync', 'write'];
  const expected = { key, grant, digest: sha([key, a.body, fromEntries(entries(a.evidence).sort()), grant]) };
  let receipt = null,
    rejected = false;
  host.cut = (_, step) => {
    if (step === cuts[0]) throw Error('worker lost at ' + cuts.shift());
  };
  host.native = () => ({
    lookup: binding => {
      if (lookups.push(binding) === 5)
        queueMicrotask(() => {
          receipt.complete = true;
        });
      return tag(binding, lookups.length === 1 ? undefined : receipt);
    },
    submitOnce(binding, input) {
      if (!rejected) {
        rejected = true;
        throw Error('uncertain submission');
      }
      submissions.push([binding, input]);
      started.resolve();
      return proceed.promise.then(() => {
        receipt = { ...value };
      });
    },
  });
  await rejects(a.judge(), /worker lost at directory-sync/);
  for (let i = 0; i < 2; i++) deepEqual(await a.judge(), unavailable);
  const active = a.judge();
  await Promise.race([
    started.promise,
    active.then(() => {
      throw Error('judge did not dispatch');
    }),
  ]);
  const b = await queueJudge(f, 'second', { model: sha('second model'), policy: sha('second policy') });
  const rotated = f.reopen({ cut: b.cut, history: new Map([[a.cut, roster]]) }),
    [claimed, queued] = f.row.judgments;
  deepEqual(
    [f.rev, claimed, queued.proof.config, queued.claim],
    [4, { ...initial, claim: expected.digest }, b.cut, undefined],
  );
  equal(await b.judge(), undefined);
  proceed.resolve();
  deepEqual(await active, unavailable);
  await rejects(a.judge(), /worker lost at write/);
  const replay = a.bind({}, rotated),
    rejudge = () => replay.judge(taskId, a.reply),
    observed = await rejudge(),
    before = f.bytes;
  deepEqual(
    [observed, receipt.complete, lookups, submissions],
    [value, true, Array(5).fill(expected), [[expected, { reply: a.body, proof: a.evidence }]]],
  );
  deepEqual([await rejudge(), f.bytes], [value, before]);
  for (const patch of [{ grant: 'rebound' }, { operation: 'act' }]) await denied(a.judge(patch, rotated));
  replay.revoke();
  await denied(rejudge());
  deepEqual(await b.judge(), unavailable);
  deepEqual(
    [f.rev, f.row.hold, f.row.judgments.map(entry => entry.outcome), lookups.length, submissions.length],
    [6, 'HOLD', [value, undefined], 6, 1],
  );
});
checkTest('judge timeout retains the worker slot and never accepts late evidence', async t => {
  const f = await enrolledFixture(),
    late = Promise.withResolvers(),
    signals = [];
  const a = await queueJudge(f, 'first'),
    b = await queueJudge(f, 'second'),
    c = await queueJudge(f, 'third');
  const timers = t.mock.timers;
  f.host.native = () => ({
    lookup(binding, abort) {
      if (signals.push(abort) === 1) {
        timers.tick(1000);
        return late.promise.then(() => tag(binding, null));
      }
      timers.setTime(Date.now() + (signals.length === 2 ? 1000 : 1001));
      return tag(binding, outcome(b, true));
    },
  });
  deepEqual(await a.judge(), unavailable);
  deepEqual([signals[0].aborted, await b.judge(), f.rev, signals.length], [true, undefined, 5, 1]);
  const before = f.bytes;
  late.resolve();
  await drain();
  deepEqual([f.bytes, signals.length], [before, 1]);
  for (const [entry, revision, count] of [
    [b, 6, 2],
    [c, 7, 3],
  ]) {
    deepEqual([await entry.judge(), f.rev, signals.length], [unavailable, revision, count]);
    equal(
      f.row.judgments.find(item => item.proof.config === entry.cut && item.key[4] === entry.evidence.turn)
        .outcome,
      undefined,
    );
  }
});
function world(journal, now, until = now) {
  const seen = journal.filter(row => (row[5] ?? row[2]) <= until),
    open = new Map(seen.map(([id, kind, at]) => [id, kind === 'session_started' ? at : null]));
  return observe(
    now,
    [...open].map(([id, from]) => (from === null ? stoppedSession(id) : running(id, from))),
    seen,
  );
}
const deniesTransition = (write, ...args) => rejects(write(...args), /requires an action receipt/);
const legacyShadow = (...ids) => ({
  at: 90,
  grants: ids.map(id => ({ id, account, at: 90, cut: { epoch, cursor: 0 } })),
  stop: null,
});
const pair = async peerTask => {
  const f = await enrolledFixture([shadowTask, otherTask, approval, foreign]);
  if (peerTask) await f.enroll([peerTask, approval], 1, peer);
  return f;
};
async function play(journal, steps, last, mask, { slots, books, state } = {}) {
  const peerTask = state && { ...shadowTask, state, shadow: legacyShadow('a') };
  const f = books ? await enrolledFixture(books) : await pair(peerTask);
  if (peerTask) await deniesTransition(f.write, 1, { ...peerTask, state: 'ready' }, peer);
  let polls = 0,
    reason;
  const poll = async (now, sid, index, until) => {
    const input = world(journal, now, until);
    if (slots) input.policy.slots = slots;
    return checkClock(f, input, sid && request(sid), { task: [taskId, otherId][index] });
  };
  for (const step of steps) {
    const [now, sid, index = (mask >> polls++) & 1, until] = [].concat(step);
    if (step === 'drop') await f.write(f.rev, { ...shadowTask, state: 'dropped' });
    else reason = (await poll(now, sid, index, until)).reason;
  }
  const spent = [];
  for (const index of books?.keys() ?? [0, 1]) spent.push((await poll(last, null, index)).spent);
  const saved = f.bytes;
  await poll(last, null, spent.length - 1);
  equal(f.bytes, saved);
  if (books)
    equal(
      f.book.rows.some(row => row.shadow?.owned),
      spent.includes(null),
    );
  if (books?.length > 1) equal((await poll(last, 'b', 0)).reason, noClock);
  return [...spent, reason];
}
const admitA = [100, 'a', 0],
  stopA = stop(130),
  admitB = [120, 'b', 1];
const late = [...closed, [...start(125), 'claude', 505], [...stop(128), 'claude', 505]];
const book = (
  at,
  cursor,
  completed,
  [after, remaining = 100, extra, granted = 100],
  row = shadowTask,
  size = 100,
) => ({
  ...row,
  declaration: { ...row.declaration, size },
  shadow: {
    at,
    cursor,
    completed,
    owned: { a: { account, epoch, at: granted, after, remaining, ...extra } },
  },
});
const seeded = (history, now, expected, ...books) => [history, [], now, expected, { books }];
const clockRows = {
  ...fromEntries(
    ['landed', 'closed'].map(state => [
      state,
      [closed, [[130, 'b']], 130, [0, 0, reserved], { slots: 1, state }],
    ]),
  ),
  'A-F1 restart spend is poll-invariant': [[...closed, start(130)], [admitA, 125, 135, 150], 150, [30, 0]],
  'C-F1 cross-task collision': [
    [a1, stop(200), start(220)],
    [admitA, 205, [210, 'a', 1], 225, [229, 'a', 1]],
    230,
    [100, 0, reserved],
  ],
  'B-F2 fresh SID clock': [[a1, stopA, start(140, 'b')], [admitA, 120, [135, 'b', 1], 145], 150, [20, 10]],
  'D-F2 incumbent occupies slot': [history, [admitA, 115, admitB], 125, [15, 0, 'reservation'], { slots: 1 }],
  'D-F2 drop retains occupancy': [
    [],
    [admitA, admitB, 'drop', [3700, 'b', 1]],
    3710,
    [0, 0, 'reservation'],
    { slots: 1 },
  ],
  'RV-1 backward clock refuses': [history, [admitA, [150, null, 0], [140, null, 0]], 150, [40, 0, noClock]],
  'forward grant preserves spend across clock rollback': [
    late,
    [
      [500, 'a', 0],
      [130, null, 0, 600],
    ],
    600,
    [3, 0, noClock],
  ],
  'forward grant fences its RID': [
    late,
    [
      [500, 'a', 0],
      [130, 'b', 1],
      [130, 'a', 1, 600],
    ],
    600,
    [3, 0, reserved],
  ],
  'B-F1 a consistent replay is not charged twice': seeded(
    [a1, stopA],
    150,
    [20],
    book(135, 2, 20, [0, 80, { released: true }]),
  ),
  'an unbound legacy cut holds': seeded(
    history,
    150,
    [null],
    book(120, 1, 0, [0, 100, { epoch: undefined }]),
  ),
  'C-F2 a partial legacy history refuses': seeded(history, 150, [null], book(120, 5, 0, [5])),
  'D-F1 a seeded completed total above the replayed closed spend refuses': seeded(
    [a1, stopA],
    150,
    [null],
    book(135, 2, 50, [0, 50, { released: true }]),
  ),
  'a lost total above the replayed spend refuses': seeded(history, 150, [null], book(135, 1, 0, [0, 0])),
  'RV-2 a re-granted sid with open time above the lost interval refuses': seeded(
    [start(10), stop(70), a1, stop(250)],
    300,
    [null],
    book(200, 3, 60, [2, 940], shadowTask, 1000),
  ),
  'transfer splits running spend at grant': seeded(
    history,
    250,
    [90, 50],
    book(150, 1, 0, [0, 90]),
    book(210, 1, 0, [1, 100, {}, 200], otherTask),
  ),
  'a closed run must match its grant provider': seeded(
    closed,
    150,
    [null],
    book(135, 2, 0, [0, 100, { account: codex }]),
  ),
};
checkTest('admission clock rows', async t => {
  for (const [name, [journal, steps, last, expected, options]] of entries(clockRows))
    await t.test(name, async () => {
      for (let mask = 0; mask < 1 << steps.filter(step => typeof step === 'number').length; mask++)
        deepEqual(
          (await play(journal, steps, last, mask, options)).slice(0, expected.length),
          expected,
          String(mask),
        );
    });
});
checkTest('roster, run and event order agree', async () => {
  const { check } = await pair();
  await check(firstObservation, req);
  for (const [journal, patch, expected] of [
    [history, {}, 15],
    [history, { account_id: alternate }, null],
    [history, { active_since: 111 }, null],
    [[['a', 'turn_started', 115], a1], {}, null],
    [closed, {}, 10],
    [closed, { availability: 'running', active_since: 110 }, null],
    [closed, { availability: 'running', account_id: alternate }, null],
  ]) {
    const input = edit(world(journal, 125), i => Object.assign(i.state.result.sessions[0], patch));
    deepEqual((await check(input)).spent, expected);
  }
  const input = observe(125, runA, [a1, ['a', 'turn_started', 130]]);
  deepEqual((await check(input)).spent, null);
});
const peer = { ...lead, lead: 'peer', subject: 'peer' };
async function unchanged(f, run, expected, label) {
  const before = f.bytes,
    result = await run(),
    after = f.bytes;
  if (after !== before) writeFileSync(f.path, before);
  deepEqual([result, after], [expected, before], label);
}
checkTest('current cap', async () => {
  const f = await pair(shadowTask),
    path = f.bookPath(peer),
    book = f.read(path),
    [row] = book.rows;
  const before = f.bytes,
    high = emptyAt({ slots: 8 });
  const ask = async (input, launch = req) => (await checkClock(f, input, launch)).reason;
  const seed = (...ids) => {
    writeFileSync(f.path, before);
    row.shadow = legacyShadow(...ids);
    put(path, book);
  };
  seed(1);
  deepEqual(
    [(await f.check(observe(90), null, peer)).spent, await ask(high, request('1')), f.read(path)],
    [0, noClock, book],
    'numeric legacy RID',
  );
  seed('z');
  deepEqual(
    [await ask(high, request('z')), await ask(emptyAt({ slots: 1 })), await ask(high, request('1'))],
    [reserved, reserved, 'admit'],
    'peer occupancy',
  );
  const fill = count => seed(...Array.from({ length: count }, (_, i) => 'z' + i));
  const revert = { at: 1 },
    queued = { queued: true };
  for (const [restriction, expected = 'admit', count = 6, queueEligible] of [
    ...[false, true].map(locked => [{ operator: 2, revert: { ...revert, locked } }]),
    ...[0, 1].map(operator => [{ operator, revert }, reserved]),
    [{ coverage: 'lost' }],
    [{ coverage: 'lost' }, reserved, 7],
    [{ queued: undefined }, unknownPolicy],
    [queued, reserved],
    [queued, 'admit', 6, true],
  ]) {
    fill(count);
    equal(
      await ask({ ...high, restriction, queueEligible }),
      expected,
      stringify([restriction, count, queueEligible]),
    );
  }
  fill(7);
  deepEqual(
    [
      await ask({ ...high, restriction: { coverage: 'unknown' } }),
      await ask(emptyAt({ slots: 8 }, 190)),
      f.read(path),
    ],
    [unknownPolicy, 'admit', book],
    'coverage recovers at seven',
  );
  const lower = () => f.setHead({ ...high.policy, slots: 6 });
  fill(6);
  const over = (name, run) => unchanged(f, async () => (await run()).reason, reserved, name);
  const stale = f.prepare(high, req);
  lower();
  await over('cap first', stale);
  const key = ownerKey(peer),
    head = f.host.reservations.current(),
    member = head.owners.get(key);
  const replace = entries => f.setHead(high.policy, { ...head, owners: new Map(entries) });
  const unexpected = f.host.root + '/book-unexpected.json';
  for (const [change, reason] of [
    [lower, reserved],
    [
      () =>
        replace([
          [ownerKey(lead), head.owners.get(ownerKey(lead))],
          ['["project","replacement"]', member],
        ]),
      noClock,
    ],
    [
      () =>
        replace([
          ...head.owners,
          [key, { ...member, tasks: new Map([[taskId, { worker: 'replacement' }]]) }],
        ]),
      noClock,
    ],
    [() => put(unexpected, book), noClock],
  ]) {
    const request = { ...req };
    f.host.beforeWrite = () => {
      change();
      request.id = 'changed';
    };
    await unchanged(f, () => ask(high, request), reason);
  }
  rmSync(unexpected);
  delete f.host.beforeWrite;
  equal(await ask(high), 'admit');
  lower();
  await over('admit first', f.prepare(high, nextRequest));
});
checkTest('last slot and retry', async t => {
  const f = await pair(shadowTask),
    input = emptyAt({ slots: 1 }),
    other = request('c', codex);
  f.setHead(input.policy);
  const queue = (...args) => queuedWrite(f.host, () => f.prepare(input, ...args)());
  const old = f.bytes,
    otherRun = await queue(other, peer),
    original = await queue(req);
  delete f.host.beforeWrite;
  const winner = await f.prepare(input, req)(),
    retry = await original(),
    refused = await otherRun();
  const replay = { reason: replayed, grants: winner.grants };
  deepEqual(
    [winner.reason, refused.reason, retry, f.row.shadow.grants, f.read(f.bookPath(peer)).rows[0].shadow],
    ['admit', reserved, replay, winner.grants, undefined],
    'shared root',
  );
  const split = await pair(shadowTask);
  equal((await split.prepare(input, other, peer, f.host.reservations)()).reason, unknownPolicy, 'split root');
  await recovery(t, f, () => f.prepare(input, req)(), { old, next: f.bytes, result: winner, replay });
});
const dispositionAt = (input, grant, proof) => ({
  ...input,
  dispositions: new Map([[grant.id, { binding: grant.binding, ...proof }]]),
});
checkTest('sealed plan generic retry', async () => {
  const { f, request, denied } = await planFixture(changesPlan, { scope: req.scope });
  deepEqual(await launch(f, request), granted);
  await denied(1);
});
checkTest('spare capacity replay and first settlement', async () => {
  const f = await pair(shadowTask),
    path = f.bookPath(peer),
    other = readFileSync(path);
  const intent = { ...req, brief: 'original', launch: [] },
    fresh = { id: 'fresh' },
    slots = { slots: 2 };
  const opening = observe(100, [], [prefixEvent], slots);
  const [grant] = (await f.check(opening, intent)).grants;
  const ask = (input, change, actor) => f.check(input, { ...intent, ...change }, actor);
  const twins = async (input, stage) => {
    const saved = f.bytes;
    const { reason, grants } = await ask(input, {}, peer);
    deepEqual(
      [reason, grants, f.bytes, readFileSync(path)],
      [reserved, [], saved, other],
      stage + ' foreign retry',
    );
    writeFileSync(path, other);
    deepEqual(
      [(await ask(input, fresh, peer)).reason, f.bytes, f.read(path).rows[0].shadow.grants[0].id],
      ['admit', saved, 'fresh'],
      stage + ' fresh ID',
    );
    writeFileSync(path, other);
  };
  await twins(opening, 'active');
  const journal = [prefixEvent, start(95), stop(120)];
  deepEqual((await f.check(observe(121, stopped, journal))).grants, [grant]);
  journal.push(start(125, 'a', 'resume'), stop(135));
  const snapshot = (sessions = stopped) => observe(140, sessions, journal, slots);
  const input = snapshot(),
    terminal = { kind: 'terminal' },
    mixed = [running('a', 125), ...stopped];
  for (const [name, reading, reason] of [
    ...[mixed, mixed.toReversed()].map(sessions => ['ambiguous roster', snapshot(sessions), noClock]),
    ...[undefined, 'invalid'].map(revision => [
      'unvalidated revision',
      { ...input, restriction: { revision } },
      unknownPolicy,
    ]),
  ])
    await unchanged(
      f,
      async () => (await f.check(dispositionAt(reading, grant, terminal))).reason,
      reason,
      name,
    );
  const settled = { ...grant, spent: 35, receipt: { binding: grant.binding, ...terminal } };
  deepEqual(await ask(dispositionAt(input, grant, terminal)), { reason: replayed, grants: [settled] });
  deepEqual(f.row.shadow.grants, [settled]);
  for (const through_seq of [1, 4])
    equal(
      (
        await f.check(
          observe(140, stopped, journal.slice(through_seq), {
            first: through_seq + 1,
            cut: { dropped: { through_seq } },
          }),
        )
      ).spent,
      35,
    );
  const {
    grants: [pending],
  } = await f.check(input, nextRequest);
  for (const change of [null, { brief: 'changed' }, { account: codex }, { launch: ['changed'] }])
    await unchanged(
      f,
      async () => {
        const { reason, grants } = await ask(input, change);
        return [reason, grants];
      },
      change ? [reserved, []] : [replayed, [settled]],
      stringify(change),
    );
  await twins(input, 'settled');
  await f.write(f.rev, { ...shadowTask, state: 'dropped' });
  input.policy.slots = 1;
  for (const fenced of [false, true]) {
    await f.check(dispositionAt(input, pending, { kind: 'no-effect', fenced }));
    equal((await ask(input, fresh, peer)).reason, fenced ? 'admit' : reserved);
  }
  equal((await f.check(input, nextRequest)).grants[0].receipt.fenced, true);
});
checkTest('missing, unregistered or corrupt peer books hold', async () => {
  const f = await pair(),
    reason = async () => (await ask(f, nextRequest)).reason;
  f.offline([], 0, peer);
  deepEqual(await reason(), noClock);
  await f.enroll([], 0, peer);
  deepEqual(
    [await reason(), (await f.check(firstObservation, null, peer)).reason],
    ['admit', 'unknown-task'],
  );
  const path = f.bookPath(peer),
    saved = readFileSync(path);
  writeFileSync(path, '{');
  deepEqual(await reason(), noClock);
  writeFileSync(path, saved);
  writeFileSync(f.host.root + '/book-' + '0'.repeat(64) + '.json', '{}');
  deepEqual(await reason(), noClock);
});
checkTest('only the holder releases, and bare references capture but joined HOLD words do not', async () => {
  const f = await enrolledFixture(),
    { bind, stop } = f,
    operator = bind({ role: 'operator' });
  f.host.native = () => ({});
  await f.write(1, { id: promiseId, kind: 'promise', state: 'closed', owner: agent });
  deepEqual(
    [
      await stop('r', 'task:1 done. promise:1 done. HOLD1HOLD HOLD\u0301HOLD.'),
      f.book.rows.slice(2).map(({ index }) => index),
    ],
    [{ resolved: [taskId, promiseId], hold: undefined, correction: null }, [0, 12]],
  );
  await operator.hold(f.rev, 'protected');
  equal((await bind(worker).read(taskId)).holder, 'lead');
  await rejects(f.act(undefined, undefined, worker), /work held/);
  await denied(bind().release(f.rev));
  await operator.release(f.rev);
  equal(f.row.holder, undefined);
  await denied(stop('h', 'x', { subject: 'lead' }));
  await stop('s', 'HOLD now.');
  await bind().release(f.rev);
  equal(f.row.hold, undefined);
});
checkTest(
  'reviewer signs, reasoned extensions and unsigned imports pass, and bad bootstraps refuse',
  async () => {
    const f = fixture();
    await f.enroll(
      [task, { ...question, state: 'approved' }, { ...approval, declaration: proof, state: 'open' }],
      1,
      lead,
      row => ({ ...lead, task: row.parent ?? taskId }),
    );
    equal(await f.write(1, { ...question, state: 'reviewed', deadline: 1800001, reason: 'r' }, worker), 2);
    for (const role of ['hook', 'scheduler'])
      equal(
        await f.bind({ role, subject: agent, action: questionId, now: 0 }).expire(questionId, 0),
        undefined,
      );
    await f.write(2, { ...task, state: 'ready' });
    await f.write(
      3,
      { ...approval, declaration: proof, result: 'r' },
      { role: 'reviewer', subject: 'review' },
    );
    equal(f.book.rows[2].approver, 'review');
    await f.write(4, f.row);
    for (const [policy, judge] of [
      [null],
      [{ ...firstObservation.policy, stallSeconds: -1 }],
      [, { model: [roster], policy: roster }],
    ])
      await rejects(f.bind({}, f.reopen(f.archive(policy, judge))).read(taskId), invalidPolicy);
    throws(() => f.bind({}, f.reopen({}, 'null')), /invalid owner registration/);
    rmSync(f.path);
    execFileSync('mkfifo', [f.path]);
    await rejects(f.bind().read(taskId), /unverified file/);
  },
);
checkTest('shadow Stop and judge receipts bind protocol, scope, turn and cut', async () => {
  const f = await enrolledFixture(),
    { cut, manifest, evidence, stop } = checkedStop(f, f.row);
  const tasks = new Map([[taskId, { worker: agent, protocol: 'other' }]]);
  for (const [patch, other, wrong] of [
    [{ turn: 'x' }],
    [{ protocol: 'other' }, tasks],
    [{}, tasks],
    ...['project', 'lead', 'task', 'reply'].map(key => [{}, undefined, { [key]: 'x' }]),
  ]) {
    f.host.checkedReply = () => ({ ...evidence, ...wrong });
    await rejects(stop(undefined, patch, other && f.reopen({ tasks: other })), /unbound shadow reply/);
  }
  f.host.checkedReply = () => evidence;
  deepEqual(await stop(), resultHold);
  const next = f.archive({ ...manifest.policy, slots: 2 }, manifest.judge);
  f.host.checkedReply = () => ({ ...evidence, config: next.cut });
  await rejects(
    stop(undefined, { cut: next.cut }, f.reopen({ cut: next.cut, history: new Map([[cut, roster]]) })),
    /judge binding changed/,
  );
  for (const key of ['config', 'model', 'policy', 'complete', 'numeric']) {
    const x = await queueJudge(f, key);
    f.host.native = () => ({
      lookup: binding =>
        tag(binding, { ...outcome(x, true), ...(key === 'numeric' ? { complete: 1 } : { [key]: roster }) }),
    });
    deepEqual(await x.judge(), unavailable);
  }
});
checkTest('protected acts bind result type, pending plans and replay', async () => {
  const declaration = { ...proof, ref: 'main' },
    gated = [];
  const f = await enrolledFixture([
    { ...task, state: 'reviewed', declaration, actions: [{ id: 'p' }] },
    ...[artifact, [result]].map((result, index) => ({
      ...approval,
      id: 'decision:' + index,
      declaration,
      expected: previous,
      result,
    })),
    { ...task, id: otherId, actions: [{ id: 'q', plan: 1 }] },
  ]);
  f.host.native = () => ({
    target: binding => tag(binding, previous),
    gate: (binding, sha) => (gated.push(sha), tag(binding, null)),
    submitOnce: binding => tag(binding, 'done'),
  });
  for (const review of ['decision:0', 'decision:1'])
    equal(await f.act({ kind: 'land', review }, 'land'), 'refused');
  deepEqual(gated, [artifact]);
  equal(await f.act({ kind: 'land' }, 'p', { role: 'replay', issuer: 'lead' }), undefined);
  equal(await f.act(undefined, 'w', onOther), 'done');
  await denied(f.act({ kind: 'x' }, 'x'));
});
checkTest('declared tree, pricing time, usage, horizon and pacing schema', async () => {
  const { tree: _, ...base } = shadowTask.declaration;
  for (const [patch, expected] of [
    [{ tree: null }, 'evidence'],
    [{}, 'admit'],
    [{ size: '1' }, 'unknown-size'],
  ]) {
    const f = await approvedFixture({ ...base, ...patch });
    equal(
      (await f.check({ ...firstObservation, source: { approval: approvalId, plan: null } }, req)).reason,
      expected,
    );
  }
  const { check } = await pair();
  const edges = [
    [1],
    [1, null],
    weeklyEdges.slice(1),
    ...[
      [0, 9001],
      [0, 7500.5],
      [2, 0],
      [3, null],
      [3, 1],
      [4, -1],
      [4, '0'],
    ].map(([index, value]) => weeklyEdges.with(index, value)),
    [...weeklyEdges, 0],
  ];
  for (const pricing of [{ gross: -1 }, { gross: null }, ...edges.map(edges => ({ edges }))])
    await rejects(check(emptyAt({ pricing })), invalidPolicy);
  equal((await check(emptyAt({ pricing: { edges: weeklyEdges } }), request('weekly'))).reason, 'admit');
  for (const [input, expected, id] of [
    [{ ...firstObservation, pricedAt: 101 }, unknownPolicy],
    [{ ...firstObservation, pricedAt: 99 }, 'admit', 'd'],
    [emptyAt({ used: 10, pricing: { gross: 20 } }), 'pacing'],
    [emptyAt({ pricing: { gross: 18 } }, 9950), 'admit'],
    ...[10000, 10001].map(now => [emptyAt({ patch: { resets_at: 10002 } }, now), unknownPolicy, 'c']),
  ])
    equal((await check(input, request(id))).reason, expected);
});
checkTest('a reviewer signature promotes a ready task to reviewed', async () => {
  const f = await enrolledFixture([{ ...task, state: 'ready' }]);
  await f.write(1, { ...approval, declaration: proof, result }, { role: 'reviewer', subject: 'review' });
  equal(f.row.state, 'reviewed');
});
checkTest('a replayed landing receipt lands only once the target holds it', async () => {
  const f = fixture(),
    input = { kind: 'land', review: approvalId };
  await f.enroll(
    [
      {
        ...task,
        state: 'reviewed',
        actions: [
          {
            id: 'land',
            digest: sha(input),
            input,
            plan: { kind: 'land', ref: 'main', expected: previous, result },
          },
        ],
      },
    ],
    1,
    lead,
    () => ({ ...lead, action: () => [lead.subject, agent, 'land', 'turn', 'land', 'k'] }),
  );
  let target;
  f.host.native = () => ({
    lookup: binding => tag(binding, result),
    target: binding => tag(binding, target),
  });
  for (const [head, receipt, state] of [
    [previous, undefined, 'reviewed'],
    [result, result, 'landed'],
  ]) {
    target = head;
    equal(
      await f.act(input, 'land', { role: 'replay', subject: 'scheduler', issuer: lead.subject, legacy: 'k' }),
      receipt,
    );
    equal(f.row.state, state);
  }
});
checkTest('a missing event provider cannot match an account prefix', async () => {
  const target = 'undefined:work',
    f = await enrolledFixture([book(100, 0, 0, [0, 100, { account: target }])]);
  const input = poll([running('a', 110, target)], a1),
    [event] = input.events.result.events;
  delete event.provider;
  equal((await checkClock(f, input)).reason, noClock);
  event.provider = 'undefined';
  equal((await checkClock(f, input)).spent, 20);
});
for (const [parent, outcome] of [
  [taskId],
  [otherId],
  [taskId, 'scope'],
  [taskId, 'no-effect'],
  [null, 'defect'],
  [null, 17],
])
  checkTest('defect custody ' + (outcome ?? parent), async () => {
    const f = fixture(),
      plan = retirePlan([]),
      launch = { ...lead, ...onOther, worker: 'next' };
    const row = {
      kind: 'promise',
      type: parent ? 'defect' : outcome,
      state: 'open',
      id: promiseId,
      parent: taskId,
      owner: agent,
      artifact: { file: 'trace' },
    };
    await f.enroll(outcome === 'defect' ? [task] : [task, row], 1, launch);
    const { read } = f.bind(),
      owner = async () => (await read(promiseId)).owner;
    if (outcome === 'defect') await f.write(f.rev, row, worker);
    await f.write(f.rev, { ...(await read(promiseId)), note: 'updated' }, worker);
    equal((await read(promiseId)).note, 'updated');
    if (!parent) return;
    f.host.native = () => ({
      preservation: b => tag(b, plan),
      submitOnce: async b => {
        equal(await owner(), lead.lead);
        return tag(b, b.key[5] ? plan.generation : sha(plan));
      },
    });
    equal(await f.act(generation), sha(plan));
    const declaration = { ...otherTask.declaration, defects: { [parent]: { [promiseId]: true } } };
    await f.write(f.rev, { ...otherTask, state: 'declared', owner: launch.worker, declaration }, launch);
    equal(await owner(), parent === taskId ? launch.worker : lead.lead);
    if (outcome) {
      if (outcome !== 'scope') await f.write(f.rev, { ...foreign, declaration }, launch);
      const { reason, grants } = await f.check(firstObservation, req, launch);
      if (outcome === 'scope') deepEqual([reason, grants], [outcome, []]);
      else {
        equal(reason, 'admit');
        equal(await owner(), launch.worker);
        const proof = { kind: outcome, fenced: true };
        const settled = await f.check(dispositionAt(firstObservation, grants[0], proof), null, launch);
        deepEqual(settled.grants[0].receipt, { binding: grants[0].binding, ...proof });
      }
      equal(await owner(), lead.lead);
    }
    const defect = await read(promiseId),
      closed = { ...defect, state: 'closed', artifact };
    await denied(f.write(f.rev, { ...defect, type: 'task' }, worker));
    await denied(f.write(f.rev, closed));
    await f.write(f.rev, { ...approval, declaration: task.declaration, defect: promiseId, artifact });
    await denied(f.write(f.rev, closed, worker));
    const revision = f.rev;
    await f.write(revision, closed);
    await rejects(f.write(revision, { ...defect, type: 'task' }), /revision conflict/);
    await denied(f.write(f.rev, { ...closed, artifact: undefined }, worker));
    const saved = await read(promiseId);
    deepEqual([f.rev, saved.state, saved.artifact], [revision + 1, 'closed', artifact]);
  });
