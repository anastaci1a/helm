import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { closeSync, openSync } from 'node:fs';
import { isDeepStrictEqual } from 'node:util';

async function locked(path, run) {
  const fd = openSync(path, 'a');
  try {
    const child = spawn('flock', ['-x', '-w', '10', '3'], { stdio: ['ignore', 'ignore', 'ignore', fd] });
    if ((await once(child, 'exit'))[0] !== 0) throw Error('host lock unavailable');
    return await run();
  } finally {
    closeSync(fd);
  }
}
const reference = /\b(task|promise|question|decision|incident):[\w-]+(?:\.[\w-]+)*/g;
const operatorHold = /(?<![\p{L}\p{M}\p{N}])HOLD(?![\p{L}\p{M}\p{N}])/iu;
const signal = /\b(?:I will|I['’]ll|promise|fault|failure|error|workaround|incident|question|decision|decided|failed)\b|\?/i;
const hash = value => createHash('sha256').update(JSON.stringify(value)).digest('hex');
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');

export function helm(store, lock) {
  const edit = run => locked(lock, async () => {
    const book = await store.read();
    const rows = new Map(book.rows.map(row => [row.id, row]));
    let revision = book.revision;
    const save = async (entries, expected = revision) => {
      if (expected !== revision) throw Error('revision conflict');
      for (const row of entries) rows.set(row.id, { ...row, revision: expected + 1 });
      await store.write(expected, { revision: expected + 1, rows: [...rows.values()] });
      return ++revision;
    };
    return run(rows, save);
  });
  return {
    write: (expected, row) => edit((rows, save) => {
      const prior = rows.get(row.id);
      if (row.id.length > 120 || row.id.match(reference)?.[0] !== row.id || !row.id.startsWith(row.kind + ':'))
        throw Error('invalid record identity');
      if (row.kind === 'task' && (!row.declaration || !states.includes(row.state) || (prior && !isDeepStrictEqual(prior.declaration, row.declaration))))
        throw Error('invalid task declaration or state');
      if (row.kind === 'question' && (!Number.isFinite(row.opened) || row.default === undefined)) throw Error('question needs opening time and default');
      if (row.deadline !== undefined && !Number.isFinite(row.deadline)) throw Error('deadline must be a finite timestamp');
      if (row.deadline > row.opened + 1800000 && !row.reason?.trim()) throw Error('extended deadline needs a reason');
      return save([{ ...row, actions: prior?.actions }], expected);
    }),
    expire: (id, now) => edit((rows, save) => {
      const row = rows.get(id);
      if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
        return save([{ ...row, state: 'expired', resolution: row.default }]);
    }),
    stop: (id, replyId, reply) => edit(async (rows, save) => {
      const task = rows.get(id);
      let hold = task.hold;
      const resolved = new Set();
      const entries = [];
      for (const { 0: sentence, index } of reply.matchAll(/[^;\r\n]+?(?:[.!?](?=["'”’\x60)\]]*(?:\s|$))|(?=[;\r\n]|$))/g)) {
        const refs = sentence.match(reference) ?? [];
        const held = operatorHold.test(sentence);
        if (!refs.length && !held && !signal.test(sentence)) continue;
        const known = refs.filter(ref => rows.has(ref));
        for (const ref of known) resolved.add(ref);
        const key = 'incident:' + hash([id, replyId, index]);
        if (rows.has(key)) continue;
        if (held) hold ||= 'HOLD';
        const state = known.length && known.length === refs.length ? 'resolved' : 'unresolved';
        entries.push({ id: key, kind: 'incident', parent: id, owner: task.owner, state, index, span: reply });
      }
      if (hold !== task.hold) entries.push({ ...task, hold });
      if (entries.length) await save(entries);
      return { resolved: [...resolved], hold, correction: entries.some(entry => entry.state === 'unresolved') ? 'Record a disposition for captured candidates.' : null };
    }),
    act(id, actionId, input, native) {
      const snapshot = structuredClone(input);
      return edit(async (rows, save) => {
        const task = rows.get(id);
        if (task?.kind !== 'task') throw Error('task unavailable');
        const actions = task.actions ?? [];
        const action = actions.find(action => action.id === actionId);
        const digest = hash(snapshot);
        const intent = action ?? { id: actionId, digest, input: snapshot };
        if (intent.digest !== digest) throw Error('action input changed');
        const update = entry => save([{ ...task, actions: action ? actions.map(item => item.id === actionId ? entry : item) : [...actions, entry] }]);
        let receipt = intent.receipt ?? (action ? await native.lookup(actionId) : null);
        if (receipt === null) {
          if (task.hold) throw Error('work held');
          if (!action) await update(intent);
          receipt = await native.run(actionId, structuredClone(intent.input));
        }
        if (receipt != null && intent.receipt == null) await update({ ...intent, receipt });
        return receipt;
      });
    },
  };
}
