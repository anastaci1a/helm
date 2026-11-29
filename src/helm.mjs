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
const quotes = /^[ \t]*>.*$|^ {0,3}(`{3,}|~{3,}).*\n[\s\S]*?(?:^ {0,3}\1[^\n]*$|(?![\s\S]))|`[^`\n]*`|"(?:(?:\\.)|[^"\\\n])*"|“[^”\n]*”|(?<![\w'’])'[^'\n]*'|‘[^’\n]*’/gm;
const signal = /\b(?:I will|I['’]ll|promise|fault|failure|error|workaround|incident|question|decision|decided|failed)\b|\?/i;
const negated = /\b(?:never|not|no)\s+(?:\w+\s+)?(?:promise|fault|failure|error|workaround|incident|question|decision)\b|\b(?:I (?:will not|won['’]t|never)|I['’]ll (?:not|never))\b/i;
const hash = value => createHash('sha256').update(JSON.stringify(value)).digest('hex');
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');

export function helm(store, lock) {
  const edit = (run, stopReplay) => locked(lock, async () => {
    const book = await store.read().catch(error => stopReplay ? null : Promise.reject(error));
    if (!book) return run();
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
      if (row.deadline > row.opened + 1800000 && !row.reason?.trim()) throw Error('extended deadline needs a reason');
      return save([{ ...row, actions: prior?.actions }], expected);
    }),
    expire: (id, now) => edit((rows, save) => {
      const row = rows.get(id);
      if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
        return save([{ ...row, state: 'expired', resolution: row.default }]);
    }),
    stop: (id, replyId, reply) => edit(async (rows, save) => {
      const { hold, owner } = rows.get(id);
      const visible = reply.replace(quotes, quote => quote.replace(/[^\r\n]/g, ' '));
      const resolved = new Set(), entries = [];
      for (const { 0: line, index } of visible.matchAll(/[^\r\n]+?(?:[.!?](?=\s|$)|(?=[\r\n]|$))/g)) {
        if (negated.test(line)) continue;
        const refs = line.match(reference) ?? [];
        for (const ref of refs.filter(ref => rows.has(ref))) resolved.add(ref);
        if (refs.length ? refs.every(ref => rows.has(ref)) : !signal.test(line)) continue;
        const key = `incident:${hash([id, replyId, index])}`;
        if (rows.has(key)) continue;
        entries.push({ id: key, kind: 'incident', parent: id, owner, state: 'unresolved', index, span: reply.slice(index, index + line.length) });
      }
      if (entries.length) await save(entries);
      return { resolved: [...resolved], hold, correction: entries.length ? 'Record a disposition for captured candidates.' : null };
    }),
    packet: (id, seen) => edit(rows => packet(rows.get(id), seen)),
    judge: (id, refs, score) => edit(async (rows, save) => {
      const start = Date.now(), controller = new AbortController();
      const timer = setTimeout(() => controller.abort(), 3000);
      const reply = Promise.resolve().then(() => score(refs.filter(ref => rows.has(ref)).slice(0, 8), controller.signal));
      const timeout = once(controller.signal, 'abort').then(() => null);
      const label = await Promise.race([timeout, reply]).catch(() => null).finally(() => clearTimeout(timer));
      return rows.has(id) && save([{ ...rows.get(id), shadow: { label: label ?? 'unavailable', ms: Date.now() - start } }]);
    }),
    act: (id, actionId, input, native, seen) => edit(async (rows, save) => {
      const task = rows?.get(id), actions = task?.actions ?? [];
      const stop = input.kind === 'deadline-stop';
      const action = rows ? actions.find(action => action.id === actionId) : stop && await store.readStop(id, actionId);
      if (rows ? task?.kind !== 'task' : !action) throw Error('task unavailable');
      const digest = hash(input), intent = action ?? { id: actionId, digest, input };
      if (intent.digest !== digest) throw Error('action input changed');
      const update = entry => task && save([{ ...task, actions: action ? actions.map(item => item.id === actionId ? entry : item) : [...actions, entry] }]);
      let receipt = intent.receipt ?? (action ? await native.lookup(actionId) : null);
      if (receipt === null) {
        if (stop && task && !isDeepStrictEqual(input, task.declaration.deadlineStop)) throw Error('deadline stop lacks approval');
        if (!stop && packet(task, seen).hold) throw Error('work held');
        if (input.kind === 'compact' && (!input.checkpoint || !input.generation || !input.continuation)) throw Error('incomplete compaction intent');
        if (input.kind === 'compact' && (await native.containers()).some(container => container.owner === task.owner)) throw Error('owned live container');
        if (!action) await update(intent);
        if (stop && task) await store.saveStop(id, intent);
        receipt = await native.run(actionId, intent.input);
      }
      if (receipt != null && intent.receipt == null) await update({ ...intent, receipt });
      return receipt;
    }, input.kind === 'deadline-stop'),
  };
}
function packet(task, seen) {
  const { id, revision, declaration, rules = [], hold, actions = [] } = task;
  const checkpoint = actions.findLast(action => action.input.kind === 'compact')?.input.checkpoint ?? task.checkpoint ?? null;
  const link = `record:${id}@${revision}`;
  const pending = actions.filter(action => action.receipt == null);
  const body = JSON.stringify({ declaration, rules, hold: hold ?? null, pending, checkpoint, revision, link });
  if (seen === revision) return { text: link, hold: Boolean(hold) };
  return body.length <= 6000 ? { text: body, hold: Boolean(hold) } : { text: `Read ${link} before resuming.`, hold: true };
}
