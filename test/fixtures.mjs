// Shared test fixtures: hosts, books, clocks, the Hull workspace and table runners. No tests and no
// import-time side effects.
import { deepEqual, equal, rejects } from 'node:assert/strict';
import childProcess from 'node:child_process';
import { createHash } from 'node:crypto';
import fs, { lstatSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';
import { promisify } from 'node:util';
import { tmpdir } from 'node:os';
import { after, test as nodeTest } from 'node:test';
import { helm } from '../src/helm.mjs';
export const test = (name, run) => nodeTest(name, { timeout: 120_000 }, run);
export const checkTest = (name, run) =>
  test(name, t => {
    t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
    t.mock.method(performance, 'now', Date.now);
    return run(t);
  });
export const { entries, fromEntries, keys } = Object,
  { parse, stringify } = JSON;
export const resultHold = {
  resolved: [],
  hold: 'HOLD',
  correction: 'Record a disposition for captured candidates.',
};
export const taskId = 'task:1',
  questionId = 'question:1',
  agent = 'agent';
export const worker = { role: 'worker', subject: agent };
export const proof = { scope: 'proof', issue: '0', name: 'agent' },
  task = { id: taskId, kind: 'task', state: 'declared', owner: agent, declaration: proof };
export const promiseId = 'promise:1';
export const question = { id: questionId, kind: 'question', state: 'open', opened: 0, default: 'continue' };
export const denied = run => rejects(run, /scope unavailable/);
export const hash = bytes => createHash('sha256').update(bytes).digest('hex'),
  sha = value => hash(stringify(value));
export const invalidPolicy = /invalid bootstrap policy/;
export const accountIds = ['claude:work', 'claude:personal', 'codex:work'],
  [account, alternate, codex] = accountIds;
export const accounts = fromEntries(accountIds.map(id => [id, ['seven_day']]));
export const shadowTask = {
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
export const approvalId = 'decision:approval',
  approval = {
    id: approvalId,
    kind: 'decision',
    parent: taskId,
    state: 'approved',
    declaration: shadowTask.declaration,
  };
export const source = {
  plan: null,
  approval: approvalId,
  target: 'base',
  hull: { verdict: 'pass', base: { tree: 'base' }, candidate: { tree: 'candidate' } },
  gate: { sha: 'source', passed: ['unit'] },
};
export const running = (id, active_since, account_id = account, activity = 'busy') => ({
  id,
  account_id,
  active_since,
  activity,
  availability: 'running',
  live_activity: { state: activity === 'idle' ? 'turn_ended' : 'working' },
});
export const stoppedSession = id => ({ id, account_id: account, availability: 'stopped' });
export const stopped = [stoppedSession('a')];
export const start = (at, id = 'a', source = 'startup') => [id, 'session_started', at, { source }];
export const stop = (at, id = 'a', detail = { reason: 'prompt_input_exit' }) => [
  id,
  'session_ended',
  at,
  detail,
];
export const a1 = start(110),
  history = [a1],
  closed = [a1, stop(120)],
  runA = [running('a', 110)];
export const request = (id = 'a', target = account) => ({ id, account: target, ...proof });
export const epoch = 'one';
export const observe = (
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
    state: { result: { snapshot: { observed_at: now, current: true, ...snapshot }, sessions } },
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
export const idle = (now, used, patch, first = 'turn_completed') =>
  observe(now, [running('a', 110, account, 'idle')], [...history, ['a', first, 120], ['a', 'idle', 125]], {
    used,
    patch,
  });
export const emptyAt = (options, now = 100) => observe(now, [], [], options);
export const reserved = 'reservation',
  replayed = 'existing-grant';
export const req = request(),
  nextRequest = request('b'),
  noClock = 'unknown-clock',
  sr = ['a', 'run_started', 109, { start: 109, start_latest: 111 }];
export const uncovered = { account_id: null, session_id: null, covered_by: [] },
  edit = (input, change) => (change(input), input);
export const activeAt = (now, options) => observe(now, runA, history, options);
export const poll = (sessions, ...journal) => observe(130, sessions, journal);
export const gapAt = gap => poll(runA, a1, ['a', 'run_gap', 120, gap]),
  cutAt = cut => activeAt(131, { cut });
export const endedAt = (now, end) => observe(now, stopped, [...history, stop(end)]);
export const visitor = observe(100, [{ ...running('x', 90), visitor: true }]);
export const firstObservation = emptyAt();
export const admitted = { reason: 'admit', underuse: true };
export const reserve = [firstObservation, admitted, req];
export const otherTree = { tree: 'other' };
export const evidence = (patch, hullPatch) => [
  { ...firstObservation, source: { ...source, ...patch, hull: { ...source.hull, ...hullPatch } } },
  'evidence',
  req,
];
export const unknownPolicy = 'unknown-policy';
export const twiceSize = 'twice-size';
export const quiet = { incidents: [] };
export const stall = { incidents: [['stall', 120]] };
export const prefixEvent = ['z', 'idle', 90];
export const prefix = { first: 5 },
  lostMark = { first: 6 };
export const retained = cut => observe(130, runA, [prefixEvent, a1], { ...prefix, cut });
export const unknownClock = { reason: noClock, spent: null };
export const observed = spent => ({ reason: 'observed', spent });
export const refusesClock = (...inputs) => inputs.map(input => [input, unknownClock]);
export const startWith = detail => poll([running('a', 120)], ['a', 'session_started', 120, detail]);
export const endWith = (reason, roster = runA) => poll(roster, a1, stop(120, req.id, { reason }));
export const delayed = at => ({ ...world([...closed, start(135)], at), now: 160 });
export const diskCap = 50 * 2 ** 30;
export const diskSample = {
  source: 'allocated',
  root: '/workspace',
  boot: 'boot',
  complete: true,
  startedAt: 0,
  finishedAt: 1,
  bytes: diskCap,
};
export const { execFileSync } = childProcess,
  execFile = promisify(childProcess.execFile);
// A child's environment: stub PATH and HOME, its variables, and a clock frozen at $NOW without timers that
// the first fs.$STALL of a live ROOT/launched moves 2.5 s on.
export const hermetic = (bin, env) => ({
  PATH: bin + ':/usr/bin',
  HOME: bin,
  NODE_OPTIONS: `--import "data:text/javascript,import fs from 'node:fs';import {syncBuiltinESMExports as s} from 'node:module';const{NOW,STALL:k}=process.env,f=fs[k];let t=+NOW||0,n=0;Date.now=performance.now=()=>t;globalThis.setTimeout=()=>{};fs[k]=(p,...a)=>(!/^(?!.*[/]dry-).*[/]launched$/.test(p)||n++||(t+=2500),f(p,...a));s()"`,
  ...env,
});
export const shell = (bin, args) =>
  execFileSync(bin, args, { cwd: workspace(), encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
export const git = (...args) =>
  shell('git', ['-c', 'user.name=Helm', '-c', 'user.email=helm@example.com', ...args]);
export const checker = import.meta.dirname + '/../.hull/hull.mjs',
  artifact = 'a'.repeat(64);
export const generation = { kind: 'retire', session: 'session', generation: 'g' },
  retire = { input: generation };
export const retirePlan = resources => ({
  ...generation,
  task: taskId,
  owner: agent,
  allocation: 'volume',
  stop: 'confirmed',
  reachable: true,
  work: 'saved',
  resources,
});
export const roster = sha('offline roster'),
  put = (path, value) => writeFileSync(path, stringify(value));
export const identity = path => {
    const { dev, ino } = lstatSync(path);
    return [dev, ino];
  },
  ownerPair = ({ project, lead }) => [project, lead],
  ownerKey = actor => stringify(ownerPair(actor));
export const lead = {
  project: 'project',
  lead: 'lead',
  worker: agent,
  task: taskId,
  role: 'lead',
  subject: 'lead',
};
export const tag = ({ key, digest, grant }, value) => ({ key, digest, grant, value });
export const unmock = t => {
  t.mock.restoreAll();
  t.mock.method(performance, 'now', Date.now);
  syncBuiltinESMExports();
};
export const mockOnce = (t, method, fault) => {
  t.mock.method(fs, method, fault, { times: 1 });
  syncBuiltinESMExports();
};
export function fixture(initial = [task]) {
  const root = mkdtempSync(workspace() + '/state-'),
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
  const offline = (rows = initial, actor = lead) => {
    const key = ownerKey(actor),
      cwd = actor.cwd ?? repo;
    const tasks = new Map(
      [
        ...rows.filter(row => row.kind === 'task').map(row => [row.id, row.owner]),
        [actor.task, actor.worker],
      ].map(([id, worker]) => [id, { worker, protocol: 'v1' }]),
    );
    owners.set(key, { cwd, aliases: new Map([[cwd, identity(cwd)]]), tasks, roster, cut: archive().cut });
    return reopen({}, key);
  };
  const enroll = (rows = initial, revision = 1, actor = lead) => {
    const opener = offline(rows, actor);
    put(bookPath(actor), {
      owner: ownerPair(actor),
      revision,
      rows: rows.map(row => ({
        revision,
        ...row,
        ...(row.kind !== 'task' && { parent: row.parent ?? actor.task }),
        ...(row.kind === 'decision' && row.state === 'approved' && { approver: actor.subject }),
      })),
    });
    return bind(actor, opener).read(actor.task);
  };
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
export const enrolledFixture = async (rows, revision) => {
  const f = fixture(rows);
  await f.enroll(rows, revision);
  return f;
};
export const diskTest = (name, prove) => {
  cases['H6 disk ' + name] = ({ f, t }) => prove(f, t);
};
export const lockPath = f => f.host.root + '/helm.lock';
export const flock = (f, fd, path = lockPath(f)) =>
  childProcess.spawnSync('flock', fd === undefined ? ['-n', path, 'true'] : ['-n', '3'], {
    stdio: ['ignore', 'ignore', 'ignore', fd ?? 'ignore'],
  }).status;
export async function withDiskLock(f, run, pending) {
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
export const otherId = 'task:other',
  otherTask = { ...shadowTask, id: otherId, declaration: { ...shadowTask.declaration, name: 'other' } },
  foreign = { ...approval, parent: otherId, declaration: otherTask.declaration },
  onOther = { task: otherId };
export const cached = { ...resultHold, correction: null },
  order = ['write', 'file-sync', 'rename', 'directory-sync'];
export const cuts = [
  ['write', false],
  ['file-sync', false],
  ['rename', false],
  ['rename', true],
  ['directory-sync', true],
  ['failed-sync', true],
];
export const fsyncError = 'fsync failed';
export const failSync = (fd, callback) => {
  equal(fs.fstatSync(fd).isDirectory(), true);
  callback(Error(fsyncError));
};
export async function recovery(t, f, run, { old, next, result, replay = result, phases = cuts }) {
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
export async function queuedWrite(host, run) {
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
export function world(journal, now, until = now) {
  const seen = journal.filter(row => (row[5] ?? row[2]) <= until),
    open = new Map(seen.map(([id, kind, at]) => [id, kind === 'session_started' ? at : null]));
  return observe(
    now,
    [...open].map(([id, from]) => (from === null ? stoppedSession(id) : running(id, from))),
    seen,
  );
}
export const dispositionAt = (input, grant, proof) => ({
  ...input,
  dispositions: new Map([[grant.id, { binding: grant.binding, ...proof }]]),
});
// The Hull clone every fixture roots its state in; a test file makes it once at load and removes it after.
export let repo;
export function workspace() {
  if (repo) return repo;
  repo = mkdtempSync(tmpdir() + '/hull-');
  after(() => rmSync(repo, { recursive: true }));
  git('clone', '-q', '--shared', '--no-checkout', import.meta.dirname + '/..', '.');
  git('checkout', '-q', '--detach', 'b892ea15614ef7019addad91f2cc4e05fd419264');
  return repo;
}
// The landing commits of the Hull workspace, made once per test file.
let landed;
export function commits() {
  if (landed) return landed;
  const [previous, result] = git('rev-parse', 'HEAD^', 'HEAD').split('\n');
  const moved = git('commit-tree', previous + '^{tree}', '-p', previous, '-m', 'target moved'),
    refreshed = git('commit-tree', 'HEAD^{tree}', '-p', moved, '-p', result, '-m', 'rebuilt merge');
  return (landed = { previous, result, moved, refreshed });
}
// Named cases that need a fixture and a native adapter; each test file adds its own and runs them last.
export const cases = {};
export function runCases(traces = {}, lifecycle = {}) {
  for (const [name, prove] of entries(cases))
    checkTest(name, async t => {
      const admission = Object.hasOwn(traces, name) || name.startsWith('H6 disk ');
      const f = fixture([admission ? shadowTask : task]);
      const intent = (id = 'action') => f.row.actions.find(action => action.id === id);
      const refused = {};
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
        // A refused key replays its refusal; only a new key dispatches again.
        submitOnce: async (binding, plan) => {
          const value =
            refused[binding.key] ??
            (await (binding.key[5] || plan.kind === 'retire'
              ? native.retire(binding.key[5], plan)
              : native.run(binding.key[4], plan)));
          if (value === 'refused') refused[binding.key] = value;
          return tag(binding, value);
        },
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
}
