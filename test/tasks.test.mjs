// Task-list manager tests: row rules, holds, questions, legacy import, review promotion and the part views.
import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import { rmSync } from 'node:fs';
import { engine } from '../src/tasks.mjs';
import {
  account,
  agent,
  approval,
  cases,
  checkTest,
  commits,
  denied,
  diskTest,
  emptyAt,
  enrolledFixture,
  execFileSync,
  firstObservation,
  fixture,
  foreign,
  invalidPolicy,
  lead,
  otherId,
  promiseId,
  proof,
  question,
  questionId,
  roster,
  runCases,
  sha,
  shadowTask,
  tag,
  task,
  taskId,
  withDiskLock,
  worker,
  workspace,
} from './fixtures.mjs';
workspace();
const { result } = commits();
Object.assign(cases, {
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
checkTest('a reviewer signature promotes a ready task to reviewed', async () => {
  const f = await enrolledFixture([{ ...task, state: 'ready' }]);
  await f.write(1, { ...approval, declaration: proof, result }, { role: 'reviewer', subject: 'review' });
  equal(f.row.state, 'reviewed');
});
checkTest('a part view saves only the task fields it owns and inserts only incidents', async () => {
  const f = await enrolledFixture([task, question]),
    incidentRow = {
      id: 'incident:view',
      kind: 'incident',
      parent: taskId,
      owner: agent,
      state: 'unresolved',
    };
  for (const [part, id, patch, refused] of [
    ['launch', taskId, { shadow: { at: 1 } }],
    ['launch', taskId, { judgments: [] }, true],
    ['launch', taskId, { declaration: { scope: 'other' } }, true],
    ['steering', taskId, { judgments: [], hold: 'HOLD' }],
    ['steering', taskId, { state: 'running' }, true],
    ['tasks', taskId, { holder: 'lead' }],
    ['tasks', taskId, { actions: [] }, true],
    ['tasks', taskId, { approver: 'lead' }, true],
    ['launch', null, incidentRow],
    ['steering', null, { ...incidentRow, id: 'promise:view', kind: 'promise' }, true],
    ['launch', questionId, { state: 'expired' }, true],
    ['tasks', questionId, { state: 'expired' }],
  ]) {
    const before = f.bytes;
    f.host.open = (host, token) => ({
      read: () =>
        engine(host, token)
          .as(part)
          .transaction('read', null, (_, { rows, save }) => save([{ ...rows.get(id), ...patch }])),
    });
    const saved = f.bind().read();
    await (refused ? rejects(saved, /protected record field/) : saved);
    equal(f.bytes === before, Boolean(refused), part + ' ' + JSON.stringify(patch));
  }
});
runCases();
