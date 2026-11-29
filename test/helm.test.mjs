import { deepEqual, equal, rejects } from 'node:assert/strict';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { test } from 'node:test';
import { helm } from '../src/helm.mjs';
const task = { id: 'task:1', kind: 'task', state: 'declared', owner: 'agent', declaration: { deadlineStop: { kind: 'deadline-stop' } } };
const question = { id: 'question:1', kind: 'question', state: 'open', opened: 0, default: 'continue' };
const stop = task.declaration.deadlineStop, work = { kind: 'work' };
const compact = { kind: 'compact', checkpoint: 'saved', generation: 2, continuation: 'continue' };
const span = 'If approved, I will send.';
const captured = (resolved = [], pending = false, hold) => ({ resolved, correction: pending ? 'Record a disposition for captured candidates.' : null, hold });
const cases = [
  ['revision conflict', [
    ['put', [{ ...task, hold: 'stale' }, 0], /revision conflict/], ['row', [0, 'hold', 'revision'], [undefined, 1]]]],
  ['retry with same action ID', [
    ['act'], ['act'], ['native', ['receipt']], ['act', [], 'receipt'], ['receipt', [], ['receipt', 1]]]],
  ['changed input under old ID refused', [['act'], ['act', [{ ...work, changed: true }], /action input changed/]]],
  ['cache loss', [
    ['act', [stop]], ['native', [null, true]], ['act', [stop]], ['native', ['recovered']],
    ['act', [stop], 'recovered'], ['receipt', [], ['recovered', 2]]]],
  ['exact reference resolves', [
    ['put', [{ id: 'promise:1', kind: 'promise', state: 'open' }], 2], ['stop', ['I will fulfill promise:1.'], captured(['promise:1'])]]],
  ['negation and quotes not captured', [
    ['stop', ['I will not send.\n"I will send."\n> I will send.\n\x60I will send.\x60\n~~~\nI will send.\n~~~'], captured()],
    ['row', [-1, 'id'], [task.id]]]],
  ['HOLD respected', [
    ['put', [{ ...task, hold: 'HOLD' }], 2], ['stop', [span], captured([], true, 'HOLD')], ['act', [], /work held/]]],
  ['unresolved candidate persisted', [
    ['stop', [span + '\nQuestion: proceed?'], captured([], true)], ['row', [-2, 'span', 'state'], [span, 'unresolved']],
    ['stop', [span + '\nQuestion: proceed?'], captured()]]],
  ['question expiry records default', [
    ['put', [{ ...question, deadline: 1800001 }], /needs a reason/], ['put', [question], 2],
    ['expire', [1799999]], ['expire', [1800000], 3], ['row', [-1, 'state', 'resolution'], ['expired', 'continue']],
    ['row', [0, 'declaration'], [task.declaration]]]],
  ['packet overflow holds work', [
    ['put', [{ ...task, rules: ['x'.repeat(6001)] }], 2], ['packet', [], { hold: true, text: 'Read record:task:1@2 before resuming.' }],
    ['act', [], /work held/], ['act', [work, 2]]]],
  ['compaction refused with a live container', [
    ['native', [undefined, false, [{ owner: task.owner, kind: 'reader' }]]], ['act', [compact], /owned live container/],
    ['native'], ['act', [compact]], ['native', ['continued']], ['act', [compact], 'continued'], ['receipt', [], ['continued', 1]]]],
  ['judge unavailable cannot clear', [
    ['stop', [span], captured([], true)], ['judge'], ['row', [-1, 'state'], ['unresolved']], ['label', [], 'unavailable']]],
];
for (const [name, steps] of cases) test(name, { timeout: 5000 }, async t => {
  const dir = mkdtempSync(tmpdir() + '/helm-'), host = { runs: 0 };
  t.after(() => rmSync(dir, { recursive: true }));
  const read = (file = 'book') => JSON.parse(readFileSync(dir + '/' + file, 'utf8'));
  const write = (file, data) => writeFileSync(dir + '/' + file, JSON.stringify(data));
  const intent = () => read().rows[0].actions[0], last = () => read().rows.at(-1);
  const store = {
    read: async () => { if (host.offline) throw Error('offline'); return read(); },
    write: async (rev, data) => { equal(read().revision, rev); write('book', data); },
    saveStop: (_, action) => write('stop', action), readStop: () => read('stop'),
  };
  const native = { lookup: async () => host.receipt, containers: async () => host.containers, async run(id, input) {
    deepEqual([intent().id, intent().input, /^[a-f0-9]{64}$/.test(intent().digest)], [id, input, true]);
    host.runs++;
  } };
  write('book', { revision: 1, rows: [{ ...task, revision: 1 }] });
  for (const [verb, args = [], expected] of steps) {
    const api = helm(store, dir + '/lock');
    const commands = {
      put: (row, rev = read().revision) => api.write(rev, row),
      act: (input = work, seen) => api.act(task.id, 'action', input, native, seen),
      native: (receipt, offline = false, containers = []) => { Object.assign(host, { receipt, offline, containers }); },
      row: (index, ...fields) => fields.map(field => read().rows.at(index)[field]),
      stop: reply => api.stop(task.id, 'reply', reply), expire: now => api.expire(question.id, now),
      judge: () => api.judge(last().id, [last().id], () => new Promise(() => {})).then(() => undefined),
      packet: () => api.packet(task.id), receipt: () => [intent().receipt, host.runs], label: () => last().shadow.label,
    };
    const run = async () => commands[verb](...args);
    if (expected instanceof RegExp) await rejects(run, expected);
    else deepEqual(await run(), expected);
  }
});
