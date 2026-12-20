// Launch interface tests: task creation, admission, clock, pacing, disk, sealed plans, landing and actions.
import { deepEqual, equal, rejects, throws } from 'node:assert/strict';
import childProcess from 'node:child_process';
import fs, { readFileSync, rmSync, writeFileSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { setImmediate as drain } from 'node:timers/promises';
import { landingEvidence } from '../src/helm.mjs';
import {
  a1,
  account,
  activeAt,
  admitted,
  agent,
  alternate,
  approval,
  approvalId,
  artifact,
  cases,
  checkTest,
  checker,
  closed,
  codex,
  commits,
  cutAt,
  cuts,
  delayed,
  denied,
  diskCap,
  diskSample,
  diskTest,
  dispositionAt,
  edit,
  emptyAt,
  endWith,
  endedAt,
  enrolledFixture,
  entries,
  epoch,
  evidence,
  execFile,
  firstObservation,
  fixture,
  flock,
  foreign,
  fromEntries,
  gapAt,
  generation,
  git,
  hash,
  history,
  identity,
  idle,
  invalidPolicy,
  keys,
  lead,
  lockPath,
  lostMark,
  nextRequest,
  noClock,
  observe,
  observed,
  onOther,
  order,
  otherId,
  otherTask,
  otherTree,
  ownerKey,
  ownerPair,
  parse,
  poll,
  prefix,
  prefixEvent,
  proof,
  put,
  question,
  questionId,
  queuedWrite,
  quiet,
  recovery,
  refusesClock,
  replayed,
  repo,
  req,
  request,
  reserve,
  reserved,
  retained,
  retire,
  retirePlan,
  runA,
  runCases,
  running,
  sha,
  shadowTask,
  shell,
  source,
  sr,
  stall,
  start,
  startWith,
  stop,
  stopped,
  stringify,
  tag,
  task,
  taskId,
  test,
  twiceSize,
  uncovered,
  unknownClock,
  unknownPolicy,
  unmock,
  visitor,
  withDiskLock,
  worker,
  workspace,
  world,
} from './fixtures.mjs';
workspace();
const { previous, result, moved, refreshed } = commits();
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
    [observe(100, [{ ...stopped[0], id: 'x', availability: 'saved' }]), 'admit', request('x')],
    [observe(100, [{ ...running('y', 90), visitor: true, availability: 'archived' }]), 'admit', request('y')],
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
  'GAP1, N2, N3: open uncovered gaps and drops hold grants': [
    reserve,
    [gapAt({ ...uncovered, to: 119 }), 'observed'],
    [cutAt({ open_gaps: [uncovered] }), noClock],
    [cutAt({ open_gaps: [{ ...uncovered, session_id: 'a', covered_by: [{ seq: 2 }] }] }), 'observed'],
    [cutAt({ open_gaps: [{}] }), noClock],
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
      activeAt(130, { snapshot: { current: false } }),
      activeAt(130, { page: { events: null } }),
      activeAt(130, { page: { cursor: 2 } }),
      poll(null, a1),
      edit(observe(130, runA, [a1, ['a', 'turn_started', 115]], { page: { cursor: 3 } }), i => {
        i.events.result.events[1].seq = 3;
      }),
      poll(runA, a1, ['a', 'turn_started', 115, {}, 'codex']),
      poll([running('a', 125)], ...closed, start(125, 'a', 'other')),
      poll(runA, stop(120)),
    ),
    [activeAt(130, { snapshot: { fresh: false } }), 'observed'],
  ],
  'N1, LIVE-RS: SR-1 runs price starts in any order': [
    reserve,
    [poll([running('a', 109)], a1, sr), 'observed'],
    [poll(stopped, sr, a1, ['a', 'run_ended', 125]), observed(15)],
    ...['saved', 'archived', 'unknown'].map(availability => [
      poll([{ ...stopped[0], availability }], sr, a1, ['a', 'run_ended', 125]),
      observed(15),
    ]),
    [poll([{ ...stopped[0], availability: 'launching' }], sr, a1, ['a', 'run_ended', 125]), noClock],
    [poll([running('a', 109)], sr, a1, ['a', 'run_ended', 125]), noClock],
    [poll([{ ...running('a', 109), availability: 'unknown' }], sr, a1), noClock],
    [poll(runA, a1, sr, sr), noClock],
    [poll([], a1), noClock],
  ],
  'p-1216-144957-18942 a granted session mid-exit keeps its slot': [
    reserve,
    ...[[{ slots: 1 }, reserved], [{}, 'admit']].map(([o, r]) => [
      observe(130, [{ ...stopped[0], availability: 'unknown' }], closed, o),
      r,
      nextRequest,
    ]),
  ],
  'clock rejects incomplete input': refusesClock(
    observe(130, {}),
    emptyAt({ page: { events: {} } }, 130),
    edit(emptyAt(), i => delete i.state.result.sessions),
    edit(emptyAt(), i => delete i.state.result.snapshot),
    ...['events', 'cursor'].map(key => edit(emptyAt(), i => delete i.events.result[key])),
    ...[{ current: 'true' }, { observed_at: '130' }].map(snapshot => emptyAt({ snapshot }, 130)),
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
    ...refusesClock(endWith(), endWith(1), endWith(' \t')),
    ...['other', 'logout'].map(reason => [endWith(reason, stopped), observed(10)]),
    [endWith('clear'), observed(20)],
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
    ...[108, 110].map(a => [
      poll([running('a', a)], sr.with(3, { start: 109, start_latest: 109 })),
      'observed',
    ]),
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
const balanced = { reason: 'admit', underuse: false },
  paced = { reason: 'pacing', underuse: false };
const weeklyEdges = [7500, 9000, 100, 0, 0];
const low = 42_920_000_000,
  high = 56_010_000_000;
const unknownDisk = 'unknown-host',
  overCap = 'disk.cap';
const grants = f => f.row.shadow?.grants.length ?? 0;
async function checkClock(f, ...args) {
  const before = f.bytes,
    result = await f.check(...args);
  if (result.spent === null) equal(f.bytes, before);
  return result;
}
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
const crashAfterSave = (_, phase) => {
  if (phase === 'directory-sync') throw Error('restart');
};
const resourcesFor = ids => ids.map(id => ({ task: taskId, owner: agent, id }));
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
    [{ ...retire, work: 'dirty', action: 'second' }],
    [{ ...retire, work: 'saved', action: 'third' }, 'retired', 2],
  ],
  'a refused stop settles the retire and a fresh retire stops again': [
    [{ ...retire, stop: 'refused' }],
    [{ ...retire, action: 'second' }, 'retired', 2],
  ],
  'execution-time stop becomes unknown after intent': [[{ ...retire, loseStop: true }, null]],
  'retire holds existing scratch with a foreign occupant': [[{ ...retire, occupied: true }]],
  'execution-time owner changes before second removal': [[{ ...retire, transfer: true }, 'refused', 1]],
};
const approvedFixture = declaration =>
  enrolledFixture([
    { ...shadowTask, declaration },
    { ...approval, declaration },
  ]);
const ask = (f, request = req, input = firstObservation) => f.check(input, request);
const launch = async (f, ...args) => [(await ask(f, ...args)).reason, grants(f)];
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
const held = [unknownDisk, 0],
  contended = ['unknown-book', 0],
  overdue = ['unknown-deadline', 0],
  granted = ['admit', 1],
  refused = [overCap, 0];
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
  if (books?.length > 1) equal((await poll(last, 'b', 0)).reason, noClock);
  return [...spent, reason];
}
const admitA = [100, 'a', 0],
  stopA = stop(130),
  admitB = [120, 'b', 1];
const late = [...closed, [...start(125), 'claude', 505], [...stop(128), 'claude', 505]];
const book = (at, target = account, granted = 100, event, row = shadowTask) => ({
  ...row,
  shadow: {
    at,
    grants: [
      {
        id: 'a',
        account: target,
        at: granted,
        cut: { epoch, cursor: event?.[0] ?? 0, ...(event && { event }) },
      },
    ],
    stop: null,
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
  'transfer splits running spend at grant': seeded(
    history,
    250,
    [90, 50],
    book(150),
    book(210, account, 200, [1, 'a', 110], otherTask),
  ),
};
const peer = { ...lead, lead: 'peer', subject: 'peer' };
async function unchanged(f, run, expected, label) {
  const before = f.bytes,
    result = await run(),
    after = f.bytes;
  if (after !== before) writeFileSync(f.path, before);
  deepEqual([result, after], [expected, before], label);
}
Object.assign(cases, {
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
});
// A halted (stopped, saved or archived) session without a grant holds no slot; any other one holds the clock.
for (const [availability, expected] of [
  ['running', noClock],
  ['launching', noClock],
  ['stale', noClock],
  ['unavailable', noClock],
  ['unknown', noClock],
  [undefined, noClock],
  ['stopped', admitted],
  ['saved', admitted],
  ['archived', admitted],
])
  traces['orphan SID ' + availability] = [
    [observe(100, [{ ...running('x', 90), availability }], [], { slots: 1 }), expected, req],
  ];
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
for (const mode of ['empty', 'removed']) {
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
    const run = () => act(generation);
    const { helm: main } = await import(
      'data:text/javascript,' +
        encodeURIComponent(git('show', '39c7958cc7dfcb4222b6d948da24c14fe7137778:src/helm.mjs'))
    );
    f.host.open = (host, token) => main({ ...host, cut: crashAfterSave }, token);
    await rejects(run(), /restart/);
    delete f.host.open;
    deepEqual(intent().plan, plan);
    for (stopped of ['wrong', plan.generation]) equal(await run(), undefined);
    equal(issued, 1);
    for (root of ['cleaned', sha('wrong')]) equal(await run(), undefined);
    equal(intent().receipt, undefined);
  };
}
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
        if (verb === 'stop') return { confirmed: plan.generation, refused: 'refused' }[stop()];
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
      deepEqual(observed, receipt === 'retired' ? sha(intent(step.action).plan) : (receipt ?? undefined));
      if (step.input?.kind === 'retire')
        deepEqual(
          calls,
          stop() !== 'confirmed'
            ? ['stop']
            : step.occupied
              ? ['stop', 'release', 'custody']
              : ['stop', 'release'],
        );
      if (receipt === null) equal(f.row.actions[0].receipt, undefined);
      const owned = receipt === 'retired' ? [] : step.transfer ? ['next'] : ['owned', 'next'];
      deepEqual([f.row.state, native.runs, keys(files)], [state, effects, [...owned, 'foreign', 'sibling']]);
    }
  };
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
checkTest('a new task needs an issue, a name and a report folder no other task holds', async () => {
  for (const legacy of [[], [{ ...shadowTask, id: 'task:legacy', declaration: { scope: 'proof' } }]]) {
    const f = await enrolledFixture([task, ...legacy]),
      launch = { ...lead, ...onOther };
    await f.enroll(undefined, undefined, launch);
    const create = declaration => f.write(f.rev, { ...task, id: otherId, declaration }, launch);
    for (const declaration of [
      { scope: 'proof' },
      { ...proof, issue: 'x' },
      { ...proof, name: '../x' },
      proof,
    ])
      await rejects(create(declaration), /invalid task declaration/);
    const revision = f.rev;
    equal(await create({ ...proof, name: 'other.1' }), revision + 1);
    for (const row of legacy)
      equal(await f.write(f.rev, { ...row, state: 'paused' }, { task: row.id }), revision + 2);
  }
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
checkTest('sealed plan APPROVE', async () => {
  const { check } = await planFixture({
    ...changesPlan,
    seal: [...changesSeal.slice(0, 5), 'APPROVE'],
    rulings: [],
  });
  equal((await check()).reason, 'admit');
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
diskTest('cleanup and refill', async f => {
  const { slot, host } = f;
  slot.sample.bytes = high;
  deepEqual(await launch(f), refused);
  await withDiskLock(f, () => {
    slot.sample = null;
  });
  // The second launch runs inside the first one's observation, so it meets the held observe.lock, never helm.lock.
  let second;
  host.observe = async (_, __, _signal, head) => {
    delete host.observe;
    await (second = launch(f));
    return { revision: head?.revision, ...firstObservation };
  };
  deepEqual([await launch(f), await second], [held, held]);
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
for (const request of [null, req])
  diskTest('failed sync ' + (request ? 'grant' : 'observation'), async (f, t) => {
    const run = () => ask(f, request),
      old = f.bytes;
    const result = await run(),
      next = f.bytes,
      replay = await run();
    await recovery(t, f, run, { old, next, result, replay, phases: [cuts.at(-1)] });
  });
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
  const [b] = (await check(firstObservation, nextRequest)).grants;
  for (const [journal, patch, expected] of [
    [history, {}, 15],
    [history, { account_id: alternate }, null],
    [history, { active_since: 111 }, 15],
    [[['a', 'turn_started', 115], ...closed], { availability: 'unknown' }, null],
    [[a1, ['a', 'turn_started', 115], a1], {}, 15],
    [closed, {}, 10],
    [closed, { availability: 'running' }, null],
    [closed, { availability: 'running', account_id: alternate }, null],
  ]) {
    const input = edit(world(journal, 125), i => Object.assign(i.state.result.sessions[0], patch));
    deepEqual((await check(input)).spent, expected);
  }
  for (const [late, spent] of [[131, undefined], [116, 0]]) {
    const ended = poll([], ...closed, ['b', 'idle', 125], ['b', 'idle', 115], ['b', 'idle', late]);
    deepEqual((await check(dispositionAt(ended, b, { kind: 'terminal' }))).grants[1].spent, spent);
  }
});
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
  const ran = { kind: 'no-effect', fenced: true };
  equal(
    (await f.check(dispositionAt(input, grant, ran))).grants[0].receipt,
    undefined,
    'a grant that ran has effect',
  );
  equal(
    (await f.check(dispositionAt(snapshot([{ ...stopped[0], availability: 'unknown' }]), grant, terminal)))
      .grants[0].receipt,
    undefined,
    'a grant mid-exit stays open',
  );
  const settled = { ...grant, spent: 35, receipt: { binding: grant.binding, ...terminal } };
  deepEqual(await ask(dispositionAt(input, grant, terminal)), { reason: replayed, grants: [settled] });
  deepEqual(f.row.shadow.grants, [settled]);
  await unchanged(
    f,
    async () =>
      (
        await f.check(
          observe(150, [running('a', 145)], [...journal, start(145, 'a', 'resume')], slots),
          nextRequest,
        )
      ).reason,
    noClock,
    'a settled session running again',
  );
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
  f.offline([], peer);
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
checkTest('protected acts bind result type, pending plans and replay', async () => {
  const declaration = { ...proof, ref: 'main' },
    gated = [];
  const f = await enrolledFixture([
    { ...task, state: 'reviewed', declaration },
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
            grant: [lead.subject, agent, 'land', 'turn', 'land', null],
          },
        ],
      },
    ],
    1,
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
      await f.act(input, 'land', { role: 'replay', subject: 'scheduler', issuer: lead.subject }),
      receipt,
    );
    equal(f.row.state, state);
  }
});
checkTest('a missing event provider cannot match an account prefix', async () => {
  const target = 'undefined:work',
    f = await enrolledFixture([book(100, target)]);
  const input = poll([running('a', 110, target)], a1),
    [event] = input.events.result.events;
  delete event.provider;
  equal((await checkClock(f, input)).reason, noClock);
  event.provider = 'undefined';
  equal((await checkClock(f, input)).spent, 20);
});
runCases(traces, lifecycle);
