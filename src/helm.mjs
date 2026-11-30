import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { closeSync, openSync, readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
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
const incident = (task, identity, evidence) => ({
  id: 'incident:' + hash([task.id, ...identity]), kind: 'incident', parent: task.id, owner: task.owner, state: 'unresolved', ...evidence,
});
const finite = Number.isFinite;
const fresh = (at, now, limit) => finite(at) && finite(now) && at <= now && now - at <= limit;
const hasBoundaries = account => typeof account === 'string' && account.startsWith('claude:');
const exhausted = window => window?.used_percent === 100;
function meter({ usage, now }, account, name) {
  const window = usage?.result?.accounts?.find?.(row => row.account_id === account)?.meter?.windows?.[name];
  if (window?.fresh !== true || !fresh(window.observed_at, now, 120)) return;
  const { cycle, cycle_started_at: start, resets_at: end, used_percent: used } = window;
  if (typeof cycle === 'string' && cycle && [start, end, used].every(finite) &&
      start <= window.observed_at && now < end && used >= 0 && used <= 100) return window;
}
function runtime(owned, { state, events, now }, prior) {
  const { snapshot, sessions } = state?.result ?? {};
  const { cursor, events: history, gap, more } = events?.result ?? {};
  const observed = snapshot?.observed_at;
  if (snapshot?.fresh !== true || !fresh(observed, now, 30) || now < prior.at || gap !== false || more !== false ||
      cursor < prior.cursor || !Array.isArray(history) || history.length !== cursor || !Array.isArray(sessions)) return;
  if (history.some((event, index) => event.seq !== index + 1)) return;
  let completed = prior.completed ?? 0;
  let running = 0;
  const stalls = new Map();
  for (const [id, claim] of owned) {
    if (!hasBoundaries(claim.account)) return;
    if (claim.released) continue;
    const session = sessions.find(row => row.id === id);
    const run = {};
    for (const { session_id, provider, kind, at, seq, detail } of history) {
      if (session_id !== id || seq <= claim.after) continue;
      if (provider !== 'claude' || !finite(at) || at < claim.at || at < run.last || at > observed) return;
      run.last = at;
      if (['session_started', 'session_ended', 'turn_started', 'compacted'].includes(kind)) run.idle = undefined;
      if (['idle', 'turn_completed'].includes(kind)) run.idle ??= at;
      if (kind === 'session_started' && !['compact', 'clear'].includes(detail?.source)) {
        if (!['startup', 'resume'].includes(detail?.source) || run.start !== undefined) return;
        run.start = at;
      } else if (kind === 'session_ended' && detail?.reason !== 'clear') {
        if (!['prompt_input_exit', 'logout'].includes(detail?.reason) || run.start === undefined) return;
        run.spent = (run.spent ?? 0) + (at - run.start);
        run.start = undefined;
      }
    }
    if (run.last === undefined && !session) continue;
    if (session?.account_id !== claim.account) return;
    if (run.start !== undefined && session.availability === 'running' && session.active_since === run.start) {
      running += (run.spent ?? 0) + (now - run.start);
      if (session.activity === 'idle' && ['idle', 'turn_ended'].includes(session.live_activity?.state)) stalls.set(id, run.idle);
    } else if (run.start === undefined && run.spent !== undefined && session.availability === 'stopped') {
      completed += run.spent;
      owned.set(id, { ...claim, released: true });
    } else return;
  }
  return { spent: completed + running, completed, stalls };
}
const checksPassed = (gate, sha, checks) => Boolean(sha && gate?.sha === sha &&
  Array.isArray(gate.passed) && Array.isArray(checks) && checks.length && checks.every(check => gate.passed.includes(check)));
const approved = (task, decision) => decision?.kind === 'decision' && decision.parent === task.id &&
  decision.state === 'approved' && isDeepStrictEqual(decision.declaration, task.declaration);
function admission(task, rows, { now, request: { id, account, scope }, source, state, policy, running, resetReceipts }, claims, remaining, windows, resets) {
  const { declaration } = task;
  if (task.hold || !['declared', 'running'].includes(task.state)) return 'held';
  if (!approved(task, rows.get(source?.approval)) || !declaration.scope || !isDeepStrictEqual(scope, declaration.scope)) return 'scope';
  if (!declaration.tree || !declaration.target || source?.target !== declaration.target ||
      source.hull?.verdict !== 'pass' || source.hull.candidate?.tree !== declaration.tree ||
      source.hull.base?.tree !== source.target || !checksPassed(source.gate, declaration.sha, declaration.checks)) return 'evidence';
  if (!/^[a-z0-9][\w-]*$/i.test(id ?? '') || claims.has(id) || !Number.isInteger(policy?.slots) ||
      claims.size >= policy.slots || remaining <= 0 ||
      state.result.sessions.some(session => session.id === id && session.availability !== 'stopped')) return 'reservation';
  const settings = policy.accounts?.[account];
  const { id: review, rate } = declaration.rateReview ?? {};
  if (!windows?.size || !review || !finite(rate) || rate <= 0) return 'unknown-policy';
  if ([...windows.values()].includes(undefined)) return 'unknown-window';
  const plan = settings?.internal_reset_epoch;
  const weekly = windows.get('seven_day');
  const receipt = resetReceipts?.[account];
  const intents = [...rows.values()].map(row => row.shadow?.resets?.[account]).filter(Boolean);
  if (intents.some(intent => !intent.confirmed && (receipt?.at !== intent.at || receipt.account_id !== account ||
      !['reset', 'alreadyRedeemed'].includes(receipt.outcome) || !weekly ||
      weekly.cycle !== receipt.cycle || weekly.cycle === intent.cycle))) return 'reset-unconfirmed';
  if (resets[account]) resets[account].confirmed = true;
  if (plan != null && (!finite(plan) || now > plan)) return 'plan-missed';
  if (now === plan) return exhausted(weekly) && settings.resets_left?.seven_day > 0 &&
    !intents.some(intent => intent.at === plan) ? 'reset-due' : 'reset-ineligible';
  if ([...windows.values()].some(exhausted)) return 'exhausted';
  const work = new Map([[id, remaining]]);
  for (const [session, claim] of claims) if (claim.account === account) work.set(session, claim.remaining);
  const active = (running ?? []).filter(session => session.account_id === account);
  if (active.some(session => !session.id || !finite(session.remaining) || session.remaining < 0)) return 'unknown-policy';
  for (const { id, remaining } of active) work.set(id, Math.max(work.get(id) ?? 0, remaining));
  const band = settings?.band;
  if (!Array.isArray(band) || band.length !== 2 || !band.every(finite) || band[0] < 0 || band[1] < band[0]) return 'unknown-policy';
  let underuse = false;
  for (const [name, window] of windows) {
    const pace = settings.windows?.[name];
    if (!pace || pace.cycle !== window.cycle || ![pace.baseline, pace.quota, pace.until].every(finite) ||
        pace.baseline < 0 || pace.baseline > window.used_percent || pace.quota <= 0) return 'unknown-policy';
    const horizon = Math.min(pace.until, window.resets_at, name === 'seven_day' ? plan ?? Infinity : Infinity) - now;
    if (horizon <= 0) return 'unknown-policy';
    const cost = [...work.values()].reduce((sum, seconds) => sum + Math.min(horizon, seconds) * rate / 3600, window.used_percent);
    if (cost > Math.min(100, pace.baseline + band[1] * pace.quota)) return 'pacing';
    underuse ||= cost < pace.baseline + band[0] * pace.quota;
  }
  return underuse ? 'underuse' : 'admit';
}
async function check(id, input, rows, save) {
  const task = rows.get(id);
  if (task?.kind !== 'task') return { reason: 'unknown-task' };
  const { now, request, policy } = input;
  const previous = task.shadow ?? {};
  const owned = new Map(Object.entries(structuredClone(previous.owned ?? {})));
  const run = runtime(owned, input, previous);
  const { size, accounts } = task.declaration;
  if (!finite(size) || size <= 0) return { reason: 'unknown-size' };
  const windows = account => new Map(accounts?.[account]?.map(name => [name, meter(input, account, name)]));
  const depleted = Object.values(previous.owned ?? {}).some(claim => !claim.released && [...windows(claim.account).values()].some(exhausted));
  const spent = run?.spent ?? null;
  const stop = previous.stop ?? (spent >= 2 * size ? 'twice-size' : depleted ? 'exhausted' : null);
  if (!run || (request && !hasBoundaries(request.account))) {
    if (stop && !previous.stop) await save([{ ...task, shadow: { ...previous, stop } }]);
    return { reason: 'unknown-clock', spent: null, stop, owned: previous.owned ?? {} };
  }
  const remaining = Math.max(0, size - spent);
  for (const claim of owned.values()) claim.remaining = remaining;
  const reservations = [...rows.values()].flatMap(row => row === task ? [...owned] : Object.entries(row.shadow?.owned ?? {}));
  const claims = new Map(reservations.filter(([, claim]) => !claim.released));
  const entries = [];
  for (const [id, at] of run.stalls) {
    if (task.state !== 'running' || task.hold || !finite(at) || !finite(policy?.stallSeconds) || now - at < policy.stallSeconds ||
        [...windows(owned.get(id).account).values()].some(window => !window || exhausted(window))) continue;
    const row = incident(task, ['stall', id, at], { reason: 'stall', session: id, at });
    if (!rows.has(row.id)) entries.push(row);
  }
  const resets = structuredClone(previous.resets ?? {});
  const measured = windows(request?.account);
  const verdict = request ? stop ? 'stop-pending' : admission(task, rows, input, claims, remaining, measured, resets) : 'observed';
  const cursor = input.events.result.cursor;
  const admitted = verdict === 'admit' || verdict === 'underuse';
  if (verdict === 'reset-due') resets[request.account] = { at: now, cycle: measured.get('seven_day').cycle };
  if (admitted) owned.set(request.id, { account: request.account, after: cursor, at: now, remaining });
  const shadow = { at: now, cursor, completed: run.completed, owned: Object.fromEntries(owned), resets, stop };
  if (entries.length || !isDeepStrictEqual(previous, shadow)) await save([...entries, { ...task, shadow }]);
  return { reason: admitted ? 'admit' : verdict, underuse: verdict === 'underuse', spent, atSize: remaining === 0, stop, owned: shadow.owned };
}
const sha256 = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
const oid = value => typeof value === 'string' && /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/.test(value);
const measured = (snapshot, tree) => snapshot?.tree === tree && sha256(snapshot?.map);
export function landingEvidence(d, hull, base, tree) {
  if (hull?.verdict !== 'pass' || !measured(hull.base, base) ||
      !measured(hull.candidate, tree) || !Array.isArray(hull.paths) || !Array.isArray(d.paths) || Object.getPrototypeOf(hull.deltas ?? []) !== Object.prototype ||
      !hull.paths.every(path => path !== '.hull/score.json' && d.paths.includes(path))) return false;
  if (!Object.keys(hull.deltas).length || !Array.isArray(d.components) || !d.components.every(name => Object.hasOwn(hull.deltas, name))) return false;
  return Object.entries(hull.deltas).every(([name, delta]) =>
      ['total', 'production', 'tests'].every(key => Number.isSafeInteger(delta?.[key]) &&
        (d.components.includes(name) ? delta[key] <= (d.positive?.[name]?.[key] ?? 0) : delta[key] === 0)));
}
function hullProof(cwd, candidate, expected, result, declaration) {
  const run = (bin, args) => execFileSync(bin, args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  const rev = ref => run('git', ['rev-parse', '--verify', ref]).trim();
  try {
    const checker = fileURLToPath(new URL('../.hull/hull.mjs', import.meta.url));
    if (createHash('sha256').update(readFileSync(checker)).digest('hex') !== declaration.checker || rev('HEAD^{commit}') !== candidate) return false;
    const hull = JSON.parse(run(process.execPath, [checker, 'check', '--base', expected]));
    return rev('HEAD^{commit}') === candidate && landingEvidence(declaration, hull, rev(expected + '^{commit}^{tree}'), rev(result + '^{commit}^{tree}'));
  } catch { return false; }
}
async function preservation(task, native) {
  const { id, owner } = task;
  const proof = structuredClone(await native.preservation(id, owner));
  if (owner && proof?.task === id && proof.owner === owner && proof.stop === 'confirmed' && proof.reachable === true &&
      ['clean', 'saved'].includes(proof.work) && Array.isArray(proof.resources))
    return { ...proof, kind: 'retire', resources: proof.resources.filter(resource => resource?.task === id && resource.owner === owner) };
}
async function clean(task, native, intent) {
  for (const resource of intent.plan.resources) {
    const current = await preservation(task, native);
    if (!current?.resources.some(item => isDeepStrictEqual(item, resource)) || !await native.remove(intent.id, structuredClone(resource))) return 'refused';
  }
  return 'cleaned';
}
async function authorize(task, rows, input, native) {
  if (input.kind === 'retire') return preservation(task, native);
  const review = rows.get(input.review);
  if (task.state !== 'reviewed' || !approved(task, review)) return;
  const { declaration: d } = task;
  if (input.kind === 'close') return !d.sha && sha256(input.artifact) && input.artifact === review.artifact ? input.artifact : undefined;
  const { expected, result } = review;
  if (!d.ref || !native.cwd || !oid(expected) || !oid(result) || expected === result || await native.target(d.ref) !== expected ||
      !checksPassed(await native.gate(result), result, d.checks) || !hullProof(native.cwd, d.sha, expected, result, d)) return;
  return { kind: 'land', ref: d.ref, expected, result };
}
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
      if (row.kind === 'task' && row.state !== prior?.state && [row.state, prior?.state].some(state => state === 'landed' || state === 'closed'))
        throw Error('terminal state requires an action receipt');
      if (row.kind === 'question' && (!Number.isFinite(row.opened) || row.default === undefined)) throw Error('question needs opening time and default');
      if (row.deadline !== undefined && !Number.isFinite(row.deadline)) throw Error('deadline must be a finite timestamp');
      if (row.deadline > row.opened + 1800000 && !row.reason?.trim()) throw Error('extended deadline needs a reason');
      return save([{ ...row, actions: prior?.actions, shadow: prior?.shadow }], expected);
    }),
    check: (id, input) => edit(check.bind(null, id, structuredClone(input))),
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
        const state = known.length && known.length === refs.length ? 'resolved' : 'unresolved';
        const row = incident(task, [replyId, index], { state, index, span: reply });
        if (rows.has(row.id)) continue;
        if (held) hold ||= 'HOLD';
        entries.push(row);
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
        let intent = action ?? { id: actionId, digest, input: snapshot };
        if (intent.digest !== digest) throw Error('action input changed');
        if (intent.receipt != null) return intent.receipt;
        const { kind } = snapshot;
        const protectedAction = ['land', 'close', 'retire'].includes(kind);
        const update = (entry, state = task.state) => save([{ ...task, state, actions: action ?
          actions.map(item => item.id === actionId ? entry : item) : [...actions, entry] }]);
        if (protectedAction && actions.some(item => item !== action && item.plan != null && item.receipt == null)) return;
        let receipt = action ? await native.lookup(actionId) : null;
        if (receipt === null) {
          if (task.hold) throw Error('work held');
          const plan = protectedAction ? await authorize(task, rows, snapshot, native) : undefined;
          if (protectedAction && (!plan || (action && !isDeepStrictEqual(plan, intent.plan)))) {
            if (action) await update({ ...intent, receipt: 'refused' });
            return 'refused';
          }
          if (kind === 'close') {
            await update({ ...intent, receipt: plan }, 'closed');
            return plan;
          }
          if (plan) intent = { ...intent, plan };
          if (!action) await update(intent);
          receipt = kind === 'retire' ? await clean(task, native, intent) : await native.run(actionId, structuredClone(intent.plan ?? intent.input));
        }
        if (receipt == null) return receipt;
        const landed = kind === 'land' && receipt !== 'refused';
        if (landed && (receipt !== intent.plan.result || await native.target(intent.plan.ref) !== receipt)) return;
        await update({ ...intent, receipt }, landed ? 'landed' : task.state);
        return receipt;
      });
    },
  };
}
