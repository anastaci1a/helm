// Helm's live host over ROOT: the registration, the attested LEAD and the sessionsation listings, shared by
// stop.mjs and the launch entry, whose cut carries the caller's state, events and usage observations. `node
// HELM/src/host.mjs ROOT WORKSPACE < CUT` declares, approves and checks one launch as LEAD, first on a
// private copy of ROOT; only a copy that admits is repeated on ROOT, and a dry cut stops at the copy. It
// prints the result as one JSON line; exit 0 admits, 1 refuses, 2 holds.
import { execFileSync, spawnSync } from 'node:child_process';
import {
  appendFileSync,
  copyFileSync,
  existsSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from 'node:fs';
import { join } from 'node:path';
import { digest, hash, inode, requireThat } from './core.mjs';
import { helm } from './helm.mjs';
/** Returns what is left of `ms` before the caller's LEAD_DEADLINE (epoch ms), if set; none once it passes. */
const left = ms => {
  const time = Math.min(ms, (process.env.LEAD_DEADLINE ?? Infinity) - Date.now());
  requireThat(time > 0, 'caller deadline passed');
  return time;
};
/** Returns one read-only `sessionsation api` result, read whole, within left(20 s): stalls reach 12 s. */
export const api = (...args) => {
  const options = { encoding: 'utf8', timeout: left(2e4), maxBuffer: Infinity },
    { ok, result } = JSON.parse(execFileSync('sessionsation', ['api', ...args], options));
  requireThat(ok, 'sessionsation api ' + args[0] + ' not ok');
  return result;
};
export const lead = caller => caller.lead && !caller.sandboxed;
const json = (root, name) => JSON.parse(readFileSync(join(root, name), 'utf8'));
// ROOT/launched: one session id per line, appended before its task row, so a row stays registered before
// its session is listed and after it leaves the listings.
const launched = root => readFileSync(join(root, 'launched'), 'utf8').split('\n').filter(Boolean);
/** The live host: owner, cut and roster from ROOT, one task per listed or launched worker, the attested
 * caller as LEAD; a credential is the task id and the bindings its verb needs. */
export function liveHost(root, workspace, caller, workers) {
  const { owner, cut, roster } = json(root, 'registration.json');
  const tasks = new Map(
    [...workers, ...launched(root)].map(worker => ['task:' + worker, { worker, protocol: 'v1' }]),
  );
  return {
    root,
    identity: inode(root),
    lock: inode(join(root, 'helm.lock')),
    version: () => cut,
    owners: new Map([
      [
        JSON.stringify(owner),
        { cwd: workspace, aliases: new Map([[workspace, inode(workspace)]]), tasks, cut, roster },
      ],
    ]),
    disk: { root: workspace },
    authenticate: ({ task, ...binding }) =>
      lead(caller()) && {
        project: owner[0],
        lead: owner[1],
        task,
        worker: tasks.get(task)?.worker,
        role: 'lead',
        subject: owner[1],
        ...binding,
      },
  };
}
/** One launch on `root`: append the id, end ended grants, write the task and its approval once, then check
 * with the cut's head and the observations taken before the deadline starts. */
async function admit(root, { workspace, me, cut, ids, disk }) {
  const { id, account, issue, name, scope, tier, size, slots, stallSeconds, windows, head } = cut,
    now = Date.now() / 1000,
    task = 'task:' + id,
    book = () => json(root, 'book-' + hash(owner) + '.json');
  if (!launched(root).includes(id) && left(1)) appendFileSync(join(root, 'launched'), id + '\n');
  const host = liveHost(root, workspace, () => me, ids),
    [[owner, { roster, cut: registered }]] = host.owners,
    names = Object.keys(windows).filter(name => windows[name]);
  // The head's own bootstrap carries this cycle's pacing; the registered bootstrap keeps its judge.
  const manifest = JSON.stringify({
      roster,
      policy: {
        slots,
        stallSeconds,
        accounts: { [account]: { windows: Object.fromEntries(names.map(name => [name, windows[name]])) } },
      },
      judge: json(root, 'bootstrap-' + registered).judge,
    }),
    revision = hash(manifest),
    bootstrap = join(root, 'bootstrap-' + revision);
  if (!existsSync(bootstrap) && left(1)) writeFileSync(bootstrap, manifest);
  const decision = {
    owners: host.owners,
    roster,
    ...head,
    cut: revision,
    revision: digest([revision, head]),
  };
  const rows = book().rows,
    grants = rows.flatMap(row => (row.shadow?.grants ?? []).map(grant => ({ ...grant, task: row.id }))),
    // LEAD's retire ends a grant. One no listed or archived session took within the hour ends with no effect:
    // its launch is past sessionsation's pre-spawn deadline (at most 1800 s), so it can never run.
    proof = ({ id, at, receipt }) =>
      !receipt &&
      (cut.retired.includes(id)
        ? { kind: 'terminal' }
        : now - at > 3600 && !ids.includes(id) && { kind: 'no-effect', fenced: true }),
    ended = grants.filter(proof),
    held = new Set(grants.map(grant => grant.id)),
    declaration = {
      issue,
      name,
      scope,
      tier,
      size,
      rateReview: { id: 'rate:' + account, rate: cut.rate },
      accounts: { [account]: names },
    };
  const request = { id, account, scope },
    { result } = cut.input.state,
    input = {
      ...cut.input,
      revision: decision.revision,
      now,
      pricedAt: cut.ts,
      state: {
        result: {
          ...result,
          sessions: result.sessions.map(s => (held.has(s.id) ? s : { ...s, visitor: true })),
        },
      },
      source: { approval: 'decision:' + id, plan: null },
      queueEligible: cut.queueEligible,
      dispositions: new Map(ended.map(grant => [grant.id, { binding: grant.binding, ...proof(grant) }])),
    };
  Object.assign(host, {
    deadline: () => performance.now() + left(Infinity),
    reservations: { root, identity: host.identity, lock: host.lock, current: () => decision },
    observe: () => input,
    disk: {
      root: workspace,
      source: 'allocated',
      read: () => ({ boot: disk.boot, now, sample: disk }),
    },
  });
  // Until Helm retires, ended grants are observed on their own tasks before this task takes its folder.
  for (const grant of ended)
    await helm(host, { task: grant.task, observation: digest(null) }).check(grant.task);
  const verbs = binding => helm(host, { task, ...binding });
  if (!rows.some(row => row.id === task)) {
    const row = { id: task, kind: 'task', state: 'declared', owner: id, declaration },
      expected = await verbs().write(book().revision, row),
      approval = { id: 'decision:' + id, kind: 'decision', parent: task, state: 'approved', declaration };
    await verbs({ approval: digest([expected, approval]) }).write(expected, approval);
  }
  return verbs({ observation: digest(request) }).check(task, request);
}
const admitted = ({ reason }) => ['admit', 'existing-grant'].includes(reason);
if (process.argv[1] === import.meta.filename) {
  const [live, workspace] = process.argv.slice(2),
    cut = JSON.parse(readFileSync(0, 'utf8')),
    copy = mkdtempSync(join(live, 'dry-'));
  let result;
  try {
    const me = api('caller');
    requireThat(lead(me), 'caller is not an unsandboxed LEAD');
    const seen = {
      workspace,
      me,
      cut,
      ids: [...cut.input.state.result.sessions, ...api('archives')].map(session => session.id),
    };
    const dry = () => {
      for (const name of readdirSync(live))
        if (/^(book-|bootstrap-|registration|launched)/.test(name))
          copyFileSync(join(live, name), join(copy, name));
      return admit(copy, seen);
    };
    writeFileSync(join(copy, 'helm.lock'), '');
    result = await dry();
    // Only a launch nothing else refuses walks the workspace.
    if (result.reason === 'unknown-host') {
      const startedAt = Date.now() / 1000,
        du = spawnSync('du', ['-sB1', '-H', ...cut.exclude.map(path => '--exclude=' + path), workspace], {
          encoding: 'utf8',
          timeout: left(45000),
        });
      // Count what exists: only vanished paths may fail.
      requireThat(
        /^(.+: No such file or directory\n)*\d+\t/.test(du.stderr + du.stdout),
        du.error?.message ?? du.stderr,
      );
      seen.disk = {
        root: workspace,
        source: 'allocated',
        boot: readFileSync('/proc/sys/kernel/random/boot_id', 'utf8').trim(),
        complete: true,
        bytes: parseInt(du.stdout),
        startedAt,
        finishedAt: Date.now() / 1000,
      };
      result = await dry();
    }
    if (admitted(result) && !cut.dry) result = await admit(live, seen);
  } catch ({ message }) {
    result = { reason: 'unknown-host', error: message };
  } finally {
    rmSync(copy, { recursive: true, force: true });
  }
  console.log(JSON.stringify(result));
  process.exitCode = admitted(result) ? 0 : /^unknown/.test(result.reason) ? 2 : 1;
}
