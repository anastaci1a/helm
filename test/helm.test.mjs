// Facade tests: traces that cross parts, and the vendored Hull bytes.
import { deepEqual, equal, rejects } from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import {
  agent,
  approval,
  artifact,
  checkTest,
  checker,
  denied,
  dispositionAt,
  enrolledFixture,
  firstObservation,
  fixture,
  foreign,
  generation,
  hash,
  lead,
  onOther,
  otherId,
  otherTask,
  promiseId,
  req,
  retirePlan,
  sha,
  tag,
  task,
  taskId,
  test,
  worker,
  workspace,
} from './fixtures.mjs';
workspace();
test('vendored Hull matches the pinned upstream bytes', () =>
  equal(hash(readFileSync(checker)), 'f6e7bd24cd49edeab5f99c72f60e4fabc5cb2d2015d27f4c2a9ead95077ff5d6'));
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
