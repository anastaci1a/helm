// Live host tests: a launched row stays registered before its session is listed; the launch entry checks a
// private copy first, writes the task, its approval and the grant on ROOT only when the copy admits, leaves
// ROOT unchanged on a dry or refused cut, and ends the grant of a session LEAD retired.
import { deepEqual, equal, rejects } from 'node:assert/strict';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { claim, round } from '../src/stop.mjs';
import {
  account,
  checkTest,
  execFileSync,
  fixture,
  lead,
  put,
  roster,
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
    observed = (sessions = [], current = true) => ({
      state: { result: { snapshot: { observed_at: now - 10, fresh: true, current }, sessions } },
      events: {
        result: {
          cut: { epoch: 'one', oldest: { seq: 1 }, open_gaps: [], dropped: null },
          cursor: 0,
          events: [],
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
  writeFileSync(bin + '/du', "#!/bin/sh\nprintf '1024\\tws\\n'\n");
  writeFileSync(
    bin + '/sessionsation',
    '#!/bin/sh\ncase $2 in caller) echo \'{"ok":true,"result":{"lead":true}}\';; *) echo \'{"ok":true,"result":[]}\';; esac\n',
  );
  chmodSync(bin + '/du', 0o755);
  chmodSync(bin + '/sessionsation', 0o755);
  const cut = (patch, sessions, current) => {
    const env = { ...process.env, PATH: bin + ':' + process.env.PATH },
      input = stringify({
        id: 's1',
        issue: '0',
        name: 'probe',
        account,
        scope: 'proof',
        tier: 3,
        size: 3600,
        rate: 36,
        windows: {
          seven_day: { baseline: 0, edges: [18.75, 25], until: now + 999, cycle: 'week' },
          five_hour: null,
        },
        head: { operator: 0, revert: null, coverage: 'healthy', queued: false },
        queueEligible: false,
        slots: 4,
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
          execFileSync(process.execPath, [import.meta.dirname + '/../src/host.mjs', root, bin + '/ws'], {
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
});
