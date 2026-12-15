// Live host tests: a launched row stays registered before its session is listed; the launch entry checks a
// private copy first, writes the task, its approval and the grant on ROOT only when the copy admits, leaves
// ROOT unchanged on a dry or refused cut, and ends the grant of a session LEAD retired or of a launch no
// session took within the hour.
import { deepEqual, equal, rejects } from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { claim, round } from '../src/stop.mjs';
import {
  account,
  checkTest,
  execFileSync,
  fixture,
  lead,
  put,
  roster,
  running,
  stoppedSession,
  stringify,
  task,
  test,
  workspace,
} from './fixtures.mjs';
workspace();
checkTest('A launched row stays registered before its session is listed', async () => {
  const f = fixture([{ ...task, owner: '1' }]);
  await f.enroll(undefined, undefined, { ...lead, worker: '1' });
  const root = f.host.root,
    listing = { sessions: [{ id: 'gone', availability: 'running' }], archives: [] },
    poll = () => round(root, mkdtempSync(workspace() + '/ws-'), () => ({ lead: true }), listing, 't');
  put(root + '/registration.json', { owner: [lead.project, lead.lead], cut: f.archive().cut, roster });
  writeFileSync(root + '/launched', '');
  claim(root, { token: 't', settled: [] });
  await rejects(poll(), /ambiguous owner book/);
  writeFileSync(root + '/launched', '1\n');
  deepEqual(await poll(), []);
});
test('The launch entry admits on ROOT only after its copy admits', () => {
  const f = fixture([]),
    root = f.host.root,
    bin = mkdtempSync(workspace() + '/bin-'),
    now = Math.floor(Date.now() / 1000),
    window = {
      fresh: true,
      current: true,
      observed_at: now - 10,
      cycle: 'week',
      cycle_started_at: 1,
      resets_at: now + 999,
      used_percent: 0,
    },
    journal = [],
    observed = (sessions = [], current = true) => ({
      state: { result: { snapshot: { observed_at: now - 10, fresh: true, current }, sessions } },
      events: {
        result: {
          cut: { epoch: 'one', oldest: { seq: 1 }, open_gaps: [], dropped: null },
          cursor: journal.length,
          events: journal,
          gap: false,
          more: false,
        },
      },
      usage: { result: { accounts: [{ account_id: account, meter: { windows: { seven_day: window } } }] } },
    });
  put(root + '/registration.json', { owner: [lead.project, lead.lead], cut: f.archive().cut, roster });
  put(f.path, { owner: [lead.project, lead.lead], revision: 0, rows: [] });
  writeFileSync(root + '/launched', '');
  mkdirSync(bin + '/ws');
  writeFileSync(bin + '/du', "#!/bin/sh\nsleep ${DU_SLEEP:-0}\nprintf '1024\\tws\\n'\n");
  writeFileSync(
    bin + '/sessionsation',
    '#!/bin/sh\ncase $2 in caller) sleep ${WAIT:-0}; echo \'{"ok":true,"result":{"lead":true}}\';; *) echo \'{"ok":true,"result":[]}\';; esac\n',
  );
  chmodSync(bin + '/du', 0o755);
  chmodSync(bin + '/sessionsation', 0o755);
  const cut = (patch, sessions, current, run = execFileSync) => {
    const env = { ...process.env, PATH: bin + ':' + process.env.PATH, LEAD_DEADLINE: undefined },
      input = stringify({
        id: 's1',
        issue: '0',
        name: 'probe',
        account,
        scope: 'proof',
        tier: 3,
        size: 3600,
        rate: 1,
        windows: {
          seven_day: { baseline: 0, edges: [18.75, 25], until: now + 999, cycle: 'week' },
          five_hour: null,
        },
        head: { operator: 0, revert: null, coverage: 'healthy', queued: false },
        queueEligible: false,
        slots: 8,
        stallSeconds: 20,
        ts: now,
        input: observed(sessions, current),
        retired: [],
        exclude: [],
        ...patch,
      });
    try {
      return [
        0,
        JSON.parse(
          run(process.execPath, [import.meta.dirname + '/../src/host.mjs', root, bin + '/ws'], {
            input,
            env,
            encoding: 'utf8',
          }),
        ).reason,
      ];
    } catch ({ status, stdout }) {
      return [status, JSON.parse(stdout).reason];
    }
  };
  const bytes = () => readFileSync(f.path, 'utf8');
  const before = bytes();
  deepEqual(cut({ dry: true }), [0, 'admit']);
  deepEqual(cut({ rate: 360 }), [1, 'pacing']);
  deepEqual(cut({}, [], false), [2, 'unknown-clock']);
  equal(bytes(), before);
  deepEqual(cut(), [0, 'admit']);
  const book = JSON.parse(bytes());
  deepEqual(
    [
      book.rows.map(row => row.id),
      book.rows[0].shadow.grants.map(grant => grant.id),
      readFileSync(root + '/launched', 'utf8'),
    ],
    [['task:s1', 'decision:s1'], ['s1'], 's1\n'],
  );
  deepEqual(cut({ id: 's2', name: 'other', slots: 1 }), [1, 'reservation']);
  // A retired session still running keeps its grant: the check holds instead of ending it.
  const retire = availability =>
    cut({ id: 's2', name: 'other', slots: 1, retired: ['s1'] }, [
      { id: 's1', account_id: account, availability },
    ]);
  deepEqual(retire('running'), [2, 'unknown-clock']);
  deepEqual(retire('stopped'), [0, 'admit']);
  // Orphans: the host admits after its caller was killed, the gate refuses the printed admit, or assign fails
  // before its register row. No session takes the grant: it keeps its slot and folder while its launch could
  // still spawn, then ends with no effect, while a session's grant of the same age stays until LEAD retires it.
  const dry = () => readdirSync(root).some(name => name.startsWith('dry-')),
    caller =
      "process.stdin.pipe(require('child_process').spawn(process.execPath, process.argv.slice(1)).stdin)",
    killed = (node, args, options) => {
      Object.assign(options, { timeout: 500, killSignal: 'SIGKILL' }).env.DU_SLEEP = '1';
      const { signal } = spawnSync(node, ['-e', caller + ';setInterval(Date, 1e3)', ...args], options),
        outlived = dry();
      while (dry()) Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 50);
      return stringify({ reason: [signal, outlived] });
    },
    hook = { session_id: 's6', provider: 'claude', source: 'hook' },
    receipts = () =>
      JSON.parse(bytes())
        .rows.flatMap(row => row.shadow?.grants ?? [])
        .map(grant => grant.id + ':' + (grant.receipt?.kind ?? 'open'))
        .join(' ');
  deepEqual(cut({ id: 's3', name: 'killed' }, [], true, killed), [0, ['SIGKILL', true]]);
  for (const [id, name] of Object.entries({ s4: 'refused', s5: 'unassigned', s6: 'worker' }))
    deepEqual(cut({ id, name }), [0, 'admit']);
  deepEqual(cut({ id: 's7', name: 'next', slots: 5 }), [1, 'reservation']);
  deepEqual(cut({ id: 's7', name: 'killed' }), [2, 'unknown-host']);
  journal.push({ ...hook, seq: 1, kind: 'session_started', at: now - 20, detail: { source: 'startup' } });
  const aged = JSON.parse(bytes()),
    taken = [stoppedSession('s2'), running('s6', now - 20)];
  for (const grant of aged.rows.flatMap(row => row.shadow?.grants ?? [])) grant.at -= 3601;
  put(f.path, aged);
  deepEqual(cut({ id: 's7', name: 'killed', slots: 3 }, taken), [0, 'admit']);
  equal(receipts(), 's1:terminal s2:open s3:no-effect s4:no-effect s5:no-effect s6:open s7:open');
  deepEqual(cut({ id: 's8', name: 'last', slots: 3 }, taken), [1, 'reservation']);
  journal.push({ ...hook, seq: 2, kind: 'session_ended', at: now - 15, detail: { reason: 'exit' } });
  taken[1] = stoppedSession('s6');
  deepEqual(cut({ id: 's8', name: 'last', slots: 3, retired: ['s6'] }, taken), [0, 'admit']);
  equal(receipts(), 's1:terminal s2:open s3:no-effect s4:no-effect s5:no-effect s6:terminal s7:open s8:open');
  // LEAD_DEADLINE `ms` ahead cuts $WAIT, $DU_SLEEP or a stall in the first fs.`stall` of ROOT/launched.
  const late = (ms, env, stall) => (node, args, o) => {
      const hook = `data:text/javascript,import fs from 'node:fs';import {syncBuiltinESMExports as s} from 'node:module';const f=fs.${stall};let n=0;fs.${stall}=(p,...a)=>(String(p).includes('/dry-')||!String(p).endsWith('/launched')||n++||Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,2500),f(p,...a));s()`;
      Object.assign(o.env, env, ms && { LEAD_DEADLINE: Date.now() + ms });
      const { status, stdout } = spawnSync(node, ['--import', hook, ...args], { ...o, timeout: 9e3 }),
        { reason, error } = JSON.parse(stdout);
      return stringify({ reason: [status, reason, error] });
    },
    live = () => [bytes(), readFileSync(root + '/launched', 'utf8'), readdirSync(root)],
    held = live(),
    s9 = (run, patch) => cut({ id: 's9', name: 'late', ...patch }, taken, true, run),
    stalled = late(2000, {}, 'readFileSync');
  // The copy admits, then the live launched read stalls past the deadline: the live admit writes nothing.
  deepEqual(s9(stalled), [0, [2, 'unknown-host', 'caller deadline passed']]);
  deepEqual(s9(late(1000, { WAIT: 30 })), [0, [2, 'unknown-host', 'spawnSync sessionsation ETIMEDOUT']]);
  deepEqual(s9(late(1000, { DU_SLEEP: 30 })), [0, [2, 'unknown-host', 'spawnSync du ETIMEDOUT']]);
  // The review's orphan: its caller is killed at 500 ms, it outlives that kill and writes nothing after.
  const orphan = (n, a, o) => killed(n, a, Object.assign(o.env, { LEAD_DEADLINE: Date.now() + 900 }) && o);
  deepEqual(s9(orphan), [0, ['SIGKILL', true]]);
  deepEqual(live(), held);
  deepEqual(s9(late(2000, {}, 'appendFileSync')), [0, [2, 'unknown-host', 'caller deadline passed']]);
  // With s9 launched, that stall passes the deadline before the live admit writes its new bootstrap.
  deepEqual(s9(stalled, { slots: 9 }), [0, [2, 'unknown-host', 'caller deadline passed']]);
  deepEqual(live(), [held[0], held[1] + 's9\n', held[2]]);
  // Without LEAD_DEADLINE, or with an ample one, a reply past the old 2 s bound admits.
  deepEqual(s9(late(0, { WAIT: 2.5 }), { dry: true }), [0, [0, 'admit', null]]);
  deepEqual(s9(late(6e4, { WAIT: 2.5 })), [0, [0, 'admit', null]]);
});
