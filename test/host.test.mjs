// Live host tests: a launched row stays registered before its session is listed; the launch entry checks a
// private copy first, writes the task, its approval and the grant on ROOT only when the copy admits, leaves
// ROOT unchanged on a dry or refused cut, and ends the grant of a session LEAD retired or of a launch no
// session took within the hour.
import { deepEqual, equal, rejects } from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { claim, round } from '../src/stop.mjs';
import {
  account,
  checkTest,
  execFileSync,
  fixture,
  hermetic,
  lead,
  observe,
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
const owner = [lead.project, lead.lead];
checkTest('A launched row stays registered before its session is listed', async () => {
  const f = fixture([{ ...task, owner: '1' }]);
  await f.enroll(undefined, undefined, { ...lead, worker: '1' });
  const root = f.host.root,
    listing = { sessions: [{ id: 'gone', availability: 'running' }], archives: [] },
    poll = () => round(root, mkdtempSync(workspace() + '/ws-'), () => ({ lead: true }), listing, 't');
  put(root + '/registration.json', { owner, cut: f.archive().cut, roster });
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
    journal = [],
    observed = (sessions = [], current = true) =>
      observe(now - 10, sessions, journal, { patch: { resets_at: now + 999 }, snapshot: { current } });
  put(root + '/registration.json', { owner, cut: f.archive().cut, roster });
  put(f.path, { owner, revision: 0, rows: [] });
  writeFileSync(root + '/launched', '');
  mkdirSync(bin + '/ws');
  writeFileSync(
    bin + '/du',
    `#!/bin/sh\ntest -z "$SWAP" || printf %s "$SWAP" > ${f.path}\n` +
      '${KILL+kill -9 $KILL}\nsleep ${DU_SLEEP:-0}\nprintf "${DU_OUT-1024\\tws\\n}"\nprintf "$DU_ERR" >&2\ntest -z "$DU_ERR"\n',
    { mode: 0o755 },
  );
  writeFileSync(
    bin + '/sessionsation',
    '#!/bin/sh\ncase $2 in caller) sleep ${WAIT:-0}; echo \'{"ok":true,"result":{"lead":true}}\';; *) echo \'{"ok":true,"result":[]}\';; esac\n',
    { mode: 0o755 },
  );
  const cut = (patch, sessions, current, run = execFileSync) => {
    const env = hermetic(bin, { NOW: now * 1e3 }),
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
  const bytes = () => readFileSync(f.path, 'utf8'),
    receipts = () =>
      JSON.parse(bytes())
        .rows.flatMap(row => row.shadow?.grants ?? [])
        .map(grant => grant.id + ':' + (grant.receipt?.kind ?? 'open'))
        .join(' ');
  const before = bytes(),
    admit = [0, 'admit'],
    reserved = [1, 'reservation'],
    clock = [2, 'unknown-clock'];
  deepEqual(cut({ dry: true }), admit);
  deepEqual(cut({}, [], false), clock);
  equal(bytes(), before);
  deepEqual(cut(), admit);
  const { rows } = JSON.parse(bytes());
  deepEqual(
    [
      rows.map(row => row.id),
      rows[0].shadow.grants.map(grant => grant.id),
      readFileSync(root + '/launched', 'utf8'),
    ],
    [['task:s1', 'decision:s1'], ['s1'], 's1\n'],
  );
  deepEqual(cut({ id: 's2', name: 'other', slots: 1 }), reserved);
  // A retired session still running keeps its grant: the check holds instead of ending it.
  const s1 = availability => [{ id: 's1', account_id: account, availability }],
    retire = (availability, patch) =>
      cut({ id: 's2', name: 'other', slots: 1, retired: ['s1'], ...patch }, s1(availability));
  deepEqual(retire('running'), clock);
  // Mid-exit (unknown, p-1216-144957-18942) it keeps its slot and holds no other launch.
  deepEqual(retire('unknown'), reserved);
  deepEqual(retire('unknown', { slots: 2, dry: true }), admit);
  // Retired mid-exit, its grant stays open: running again, it holds the clock. ROOT is then restored.
  const saved = bytes();
  deepEqual(retire('unknown', { slots: 2 }), admit);
  equal(receipts(), 's1:open s2:open');
  deepEqual(cut({ id: 's3', name: 'third', dry: true }, s1('running')), clock);
  writeFileSync(f.path, saved);
  deepEqual(retire('stopped'), admit);
  // Orphans: the host admits after its caller was killed, the gate refuses the printed admit, or assign fails
  // before its register row. No session takes the grant: it keeps its slot and folder while its launch could
  // still spawn, then ends with no effect, while a session's grant of the same age stays until LEAD retires it.
  const caller =
      "process.env.KILL=process.pid;require('child_process').spawn(process.execPath,process.argv.slice(1),{stdio:'inherit'})",
    // LEAD_DEADLINE `ms` past NOW cuts $WAIT, $DU_SLEEP or $STALL. Under `-e caller`, $du kills the caller.
    late =
      (ms, env, ...caller) =>
      (node, args, o) => {
        Object.assign(o.env, env, ms && { LEAD_DEADLINE: now * 1e3 + ms });
        const { status, signal, stdout } = spawnSync(node, [...caller, ...args], o),
          { reason, error } = JSON.parse(stdout);
        return stringify({ reason: [status ?? signal, reason, error] });
      };
  deepEqual(cut({ id: 's3', name: 'killed' }, [], true, late(0, {}, '-e', caller)), [
    0,
    ['SIGKILL', 'admit', null],
  ]);
  for (const [id, name] of Object.entries({ s4: 'refused', s5: 'unassigned', s6: 'worker' }))
    deepEqual(cut({ id, name }), admit);
  deepEqual(cut({ id: 's7', name: 'next', slots: 5 }), reserved);
  deepEqual(cut({ id: 's7', name: 'killed' }), [2, 'unknown-host']);
  journal.push(['s6', 'session_started', now - 20, { source: 'startup' }]);
  const aged = JSON.parse(bytes()),
    taken = [stoppedSession('s2'), running('s6', now - 20)];
  for (const grant of aged.rows.flatMap(row => row.shadow?.grants ?? [])) grant.at -= 3601;
  put(f.path, aged);
  deepEqual(cut({ id: 's7', name: 'killed', slots: 3 }, taken), admit);
  equal(receipts(), 's1:terminal s2:open s3:no-effect s4:no-effect s5:no-effect s6:open s7:open');
  deepEqual(cut({ id: 's8', name: 'last', slots: 3 }, taken), reserved);
  journal.push(['s6', 'session_ended', now - 15, { reason: 'exit' }]);
  taken[1] = stoppedSession('s6');
  deepEqual(cut({ id: 's8', name: 'last', slots: 3, retired: ['s6'] }, taken), admit);
  equal(receipts(), 's1:terminal s2:open s3:no-effect s4:no-effect s5:no-effect s6:terminal s7:open s8:open');
  const live = () => [bytes(), readFileSync(root + '/launched', 'utf8'), readdirSync(root)],
    held = live(),
    s9 = (run, patch) => cut({ id: 's9', name: 'late', ...patch }, taken, true, run),
    stalled = late(2000, { STALL: 'readFileSync' }),
    walking = late(1000, { DU_SLEEP: 30 }),
    out = (status, reason, error = null) => [0, [status, reason, error]],
    host = error => out(2, 'unknown-host', error),
    deadline = host('caller deadline passed'),
    admits = out(0, 'admit');
  // The copy admits, then the live launched read stalls past the deadline: the live admit writes nothing.
  deepEqual(s9(stalled), deadline);
  deepEqual(s9(late(1000, { WAIT: 30 })), host('spawnSync sessionsation ETIMEDOUT'));
  deepEqual(s9(walking), host('spawnSync du ETIMEDOUT'));
  deepEqual(s9(walking, { rate: 360 }), out(1, 'pacing'));
  // Vanished paths are not counted (p-1216-142047-7264); any other error or no total refuses.
  const gone = "du: cannot access 'x': No such file or directory\\n",
    denied = gone + 'du: y: Permission denied\\n',
    walk = env => s9(late(0, env), { dry: true }),
    refused = stderr => host(stderr.replaceAll('\\n', '\n'));
  deepEqual(walk({ DU_ERR: gone + gone }), admits);
  deepEqual(walk({ DU_OUT: '60000000000\\t' }), out(1, 'disk.cap'));
  deepEqual(walk({ DU_ERR: denied }), refused(denied));
  deepEqual(walk({ DU_ERR: gone, DU_OUT: '' }), refused(gone));
  // The review's orphan: $du kills its caller, it outlives that kill and writes nothing after.
  deepEqual(s9(late(2000, { STALL: 'readFileSync' }, '-e', caller)), [
    0,
    ['SIGKILL', 'unknown-host', 'caller deadline passed'],
  ]);
  deepEqual(live(), held);
  deepEqual(s9(late(2000, { STALL: 'appendFileSync' })), deadline);
  // With s9 launched, that stall passes the deadline before the live admit writes its new bootstrap.
  deepEqual(s9(stalled, { slots: 9 }), deadline);
  deepEqual(live(), [held[0], held[1] + 's9\n', held[2]]);
  // Without LEAD_DEADLINE, or with an ample one, a reply past the old 2 s bound admits.
  deepEqual(walk({ WAIT: 2.5 }), admits);
  deepEqual(s9(late(6e4, { WAIT: 2.5 })), admits);
  // Another launch is granted while $du walks the last slot: this one is refused, ROOT's book stays as swapped.
  const two = bytes();
  writeFileSync(f.path, held[0]);
  deepEqual(s9(late(0, { SWAP: two }), { id: 's10', name: 'racer', slots: 4 }), out(1, 'reservation'));
  equal(bytes(), two);
});
