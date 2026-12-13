// Agent steering tests: Stop capture, HOLD, the shadow judge and report-back filings.
import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { setImmediate as drain } from 'node:timers/promises';
import {
  account,
  agent,
  cached,
  cases,
  checkTest,
  denied,
  enrolledFixture,
  entries,
  fixture,
  fromEntries,
  git,
  keys,
  lead,
  ownerPair,
  parse,
  promiseId,
  put,
  queuedWrite,
  recovery,
  resultHold,
  roster,
  runCases,
  sha,
  shadowTask,
  stringify,
  tag,
  task,
  taskId,
  withDiskLock,
  workspace,
} from './fixtures.mjs';
workspace();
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
Object.assign(cases, {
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
});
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
// Report-back: one filing line is one incident row; nothing else in the book changes, and the cap holds.
checkTest('file reads a task report folder into insert-only incident rows', async () => {
  const f = await enrolledFixture(),
    root = mkdtempSync(workspace() + '/ws-'),
    folder = root + '/feedback/issues/0-agent',
    lines = (...rows) => writeFileSync(folder + '/filings.jsonl', rows.map(stringify).join('\n') + '\n');
  const file = () => f.bind().file(taskId),
    reasons = rows => rows.map(row => row.reason),
    before = f.row;
  mkdirSync(folder, { recursive: true });
  f.host.disk = { ...f.host.disk, root };
  const done = { task: taskId, type: 'status', text: 'DONE feedback/issues/0-agent/RESULT.md@abc' };
  lines(
    done,
    { ...done, text: 'finished' },
    { ...done, task: 'task:other' },
    { ...done, type: 'workaround' },
  );
  deepEqual(reasons(await file()), ['filing', 'unreadable filing']);
  deepEqual([f.row, (await file()).length], [before, 0]);
  rmSync(folder, { recursive: true });
  symlinkSync(root, folder);
  deepEqual(reasons(await file()), ['filings unreadable']);
  rmSync(folder);
  mkdirSync(folder);
  lines(
    ...Array.from({ length: 400 }, (_, index) => ({ ...done, text: 'WORKING ' + 'é'.repeat(200) + index })),
  );
  const flood = await file(),
    stored = f.book.rows.filter(row => row.source === 'filings' && row.reason !== 'filings over cap');
  equal(flood.filter(row => row.reason === 'filings over cap').length, 1);
  equal(
    stored.reduce((sum, row) => sum + Buffer.byteLength(stringify({ ...row, revision: undefined })), 0) <=
      65536,
    true,
  );
  deepEqual([f.row, (await file()).length], [before, 0]);
  const revision = f.rev;
  f.host.disk = undefined;
  deepEqual([await file(), f.rev], [[], revision]);
  await denied(f.bind({ role: 'worker', subject: agent }).file(taskId));
});
runCases();
