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
for (const [name, prove] of Object.entries(cases)) test(name, { timeout: 5000 }, async t => {
  const dir = mkdtempSync(tmpdir() + '/helm-');
  t.after(() => rmSync(dir, { recursive: true }));
  const file = dir + '/book';
  const read = () => JSON.parse(readFileSync(file, 'utf8'));
  writeFileSync(file, JSON.stringify({ revision: 1, rows: [{ ...task, revision: 1 }] }));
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
