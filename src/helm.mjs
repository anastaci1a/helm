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
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');
const ordered = (...values) => values.every((value, i) => Number.isFinite(value) && (i === 0 || values[i - 1] <= value));
const fresh = (at, now, limit) => ordered(at, now) && now - at <= limit;
const positive = value => Number.isFinite(value) && value > 0;
const hasBoundaries = account => typeof account === 'string' && account.startsWith('claude:');
const exhausted = window => window?.used_percent === 100;
const may = (task, states) => !task.hold && states.includes(task.state);
const owns = (id, owner, record) => record?.task === id && record.owner === owner;
const valid = (shape, value) => Object.entries(shape).every(([key, rule]) =>
  typeof rule === 'function' ? rule(value?.[key]) : rule === value?.[key]);
const taskShape = { declaration: Boolean, state: state => states.includes(state) };
const questionShape = { opened: Number.isFinite, default: value => value !== undefined };
const windowShape = { fresh: true, cycle: cycle => typeof cycle === 'string' && Boolean(cycle),
  cycle_started_at: Number.isFinite, resets_at: Number.isFinite };
const preservationShape = { stop: 'confirmed', reachable: true, work: work => ['clean', 'saved'].includes(work), resources: Array.isArray };
const sha256 = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
const oid = value => typeof value === 'string' && /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/.test(value);
const treeMatches = (snapshot, tree, measured = false) => snapshot?.tree === tree && (!measured || sha256(snapshot?.map));
const incident = (task, identity, evidence) => ({
  id: 'incident:' + hash(JSON.stringify([task.id, ...identity])), kind: 'incident', parent: task.id, owner: task.owner, state: 'unresolved', ...evidence,
});
function meter({ usage, now }, account, name) {
  const window = usage?.result?.accounts?.find?.(row => row.account_id === account)?.meter?.windows?.[name];
  if (valid(windowShape, window) && fresh(window.observed_at, now, 120) &&
      window.cycle_started_at <= window.observed_at && now < window.resets_at && ordered(0, window.used_percent, 100)) return window;
}
function runtime(owned, { state, events, now }, prior) {
  const { snapshot, sessions } = state?.result ?? {};
  const { cursor, events: history } = events?.result ?? {};
  const observed = snapshot?.observed_at;
  if (snapshot?.fresh !== true || !fresh(observed, now, 30) || now < prior.at || !valid({ gap: false, more: false }, events?.result) ||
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
      if (provider !== 'claude' || !ordered(at, observed) || at < claim.at || at < run.last) return;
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
  return { spent: completed + running, completed, stalls, cursor };
}
const checksPassed = (gate, sha, checks) => Boolean(sha && gate?.sha === sha &&
  valid({ passed: Array.isArray }, gate) && Array.isArray(checks) && checks.length && checks.every(check => gate.passed.includes(check)));
const approved = (task, decision) => decision?.kind === 'decision' && decision.parent === task.id &&
  decision.state === 'approved' && isDeepStrictEqual(decision.declaration, task.declaration);
function admission(task, rows, { now, request: { id, account, scope }, source, state, policy, running, resetReceipts }, claims, remaining, windows, resets) {
  const { declaration } = task;
  if (!may(task, ['declared', 'running'])) return 'held';
  if (!approved(task, rows.get(source?.approval)) || !declaration.scope || !isDeepStrictEqual(scope, declaration.scope)) return 'scope';
  if (!declaration.tree || !declaration.target || source?.target !== declaration.target ||
      source.hull?.verdict !== 'pass' || !treeMatches(source.hull.candidate, declaration.tree) ||
      !treeMatches(source.hull.base, source.target) || !checksPassed(source.gate, declaration.sha, declaration.checks)) return 'evidence';
  if (!/^[a-z0-9][\w-]*$/i.test(id ?? '') || claims.has(id) || !Number.isInteger(policy?.slots) ||
      claims.size >= policy.slots || remaining <= 0 ||
      state.result.sessions.some(session => session.id === id && session.availability !== 'stopped')) return 'reservation';
  const { band, internal_reset_epoch: plan, resets_left, windows: pacing } = policy.accounts?.[account] ?? {};
  const { id: review, rate } = declaration.rateReview ?? {};
  if (!windows?.size || !review || !positive(rate)) return 'unknown-policy';
  if ([...windows.values()].includes(undefined)) return 'unknown-window';
  const weekly = windows.get('seven_day');
  const receipt = resetReceipts?.[account];
  const intents = [...rows.values()].map(row => row.shadow?.resets?.[account]).filter(Boolean);
  if (intents.some(intent => !intent.confirmed && (receipt?.at !== intent.at || receipt.account_id !== account ||
      !['reset', 'alreadyRedeemed'].includes(receipt.outcome) || !weekly ||
      weekly.cycle !== receipt.cycle || weekly.cycle === intent.cycle))) return 'reset-unconfirmed';
  if (resets[account]) resets[account].confirmed = true;
  if (plan != null && !ordered(now, plan)) return 'plan-missed';
  if (now === plan) return exhausted(weekly) && resets_left?.seven_day > 0 &&
    !intents.some(intent => intent.at === plan) ? 'reset-due' : 'reset-ineligible';
  if ([...windows.values()].some(exhausted)) return 'exhausted';
  const work = new Map([[id, remaining]]);
  for (const [session, claim] of claims) if (claim.account === account) work.set(session, claim.remaining);
  const active = (running ?? []).filter(session => session.account_id === account);
  if (active.some(session => !session.id || !ordered(0, session.remaining))) return 'unknown-policy';
  for (const { id, remaining } of active) work.set(id, Math.max(work.get(id) ?? 0, remaining));
  if (!Array.isArray(band) || band.length !== 2 || !band.every(Number.isFinite) || band[0] < 0 || band[1] < band[0]) return 'unknown-policy';
  let underuse = false;
  for (const [name, window] of windows) {
    const pace = pacing?.[name];
    if (!pace || pace.cycle !== window.cycle || !ordered(0, pace.baseline, window.used_percent) ||
        !positive(pace.quota) || !Number.isFinite(pace.until)) return 'unknown-policy';
    const horizon = Math.min(pace.until, window.resets_at, name === 'seven_day' ? plan ?? Infinity : Infinity) - now;
    if (horizon <= 0) return 'unknown-policy';
    const cost = [...work.values()].reduce((sum, seconds) => sum + Math.min(horizon, seconds) * rate / 3600, window.used_percent);
    if (cost > Math.min(100, pace.baseline + band[1] * pace.quota)) return 'pacing';
    underuse ||= cost < pace.baseline + band[0] * pace.quota;
  }
  return underuse ? 'underuse' : 'admit';
}
async function check(id, input, { rows, save, stageOnce }) {
  const task = rows.get(id);
  if (task?.kind !== 'task') return { reason: 'unknown-task' };
  const { now, request, policy } = input;
  const previous = task.shadow ?? {};
  const owned = new Map(Object.entries(structuredClone(previous.owned ?? {})));
  const run = runtime(owned, input, previous);
  const { size, accounts } = task.declaration;
  if (!positive(size)) return { reason: 'unknown-size' };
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
    if (!may(task, ['running']) || !Number.isFinite(at) || !Number.isFinite(policy?.stallSeconds) || now - at < policy.stallSeconds ||
        [...windows(owned.get(id).account).values()].some(window => !window || exhausted(window))) continue;
    stageOnce(entries, incident(task, ['stall', id, at], { reason: 'stall', session: id, at }));
  }
  const resets = structuredClone(previous.resets ?? {});
  const measured = windows(request?.account);
  const verdict = request ? stop ? 'stop-pending' : admission(task, rows, input, claims, remaining, measured, resets) : 'observed';
  const admitted = verdict === 'admit' || verdict === 'underuse';
  if (verdict === 'reset-due') resets[request.account] = { at: now, cycle: measured.get('seven_day').cycle };
  if (admitted) owned.set(request.id, { account: request.account, after: run.cursor, at: now, remaining });
  const shadow = { at: now, cursor: run.cursor, completed: run.completed, owned: Object.fromEntries(owned), resets, stop };
  if (entries.length || !isDeepStrictEqual(previous, shadow)) await save([...entries, { ...task, shadow }]);
  return { reason: admitted ? 'admit' : verdict, underuse: verdict === 'underuse', spent, atSize: remaining === 0, stop, owned: shadow.owned };
}
export function landingEvidence(d, hull, base, tree) {
  if (hull?.verdict !== 'pass' || !treeMatches(hull.base, base, true) || !treeMatches(hull.candidate, tree, true) ||
      !Array.isArray(hull.paths) || !Array.isArray(d.paths) || Object.getPrototypeOf(hull.deltas ?? []) !== Object.prototype ||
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
    if (hash(readFileSync(checker)) !== declaration.checker || rev('HEAD^{commit}') !== candidate) return false;
    const hull = JSON.parse(run(process.execPath, [checker, 'check', '--base', expected]));
    return rev('HEAD^{commit}') === candidate && landingEvidence(declaration, hull, rev(expected + '^{commit}^{tree}'), rev(result + '^{commit}^{tree}'));
  } catch { return false; }
}
async function preservation(task, native) {
  const { id, owner } = task;
  const proof = structuredClone(await native.preservation(id, owner));
  if (owner && owns(id, owner, proof) && valid(preservationShape, proof))
    return { ...proof, kind: 'retire', resources: proof.resources.filter(resource => owns(id, owner, resource)) };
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
function rowBook(store, { rows: records, revision }) {
  const rows = new Map(records.map(row => [row.id, row]));
  const stageOnce = (entries, row) => !rows.has(row.id) && entries.push(row);
  async function save(entries, expected = revision) {
    if (expected !== revision) throw Error('revision conflict');
    for (const row of entries) rows.set(row.id, { ...row, revision: expected + 1 });
    await store.write(expected, { revision: expected + 1, rows: [...rows.values()] });
    return ++revision;
  }
  function write(expected, { judgments: _judgments, ...row }) {
    const prior = rows.get(row.id);
    if (row.id.length > 120 || row.id.match(reference)?.[0] !== row.id || !row.id.startsWith(row.kind + ':')) throw Error('invalid record identity');
    if (row.kind === 'task' && (!valid(taskShape, row) || (prior && !isDeepStrictEqual(prior.declaration, row.declaration))))
      throw Error('invalid task declaration or state');
    if (row.kind === 'task' && row.state !== prior?.state && [row.state, prior?.state].some(state => state === 'landed' || state === 'closed'))
      throw Error('terminal state requires an action receipt');
    if (row.kind === 'question' && !valid(questionShape, row)) throw Error('question needs opening time and default');
    if (row.deadline !== undefined && !Number.isFinite(row.deadline)) throw Error('deadline must be a finite timestamp');
    if (row.deadline > row.opened + 1800000 && !row.reason?.trim()) throw Error('extended deadline needs a reason');
    return save([{ ...row, actions: prior?.actions, shadow: prior?.shadow,
      ...prior?.judgments && { judgments: prior.judgments } }], expected);
  }
  return { rows, stageOnce, save, write };
}
// The host supplies shadow enrollment and the checked evidence for that turn.
export function helm(store, lock, shadow) {
  const edit = run => locked(lock, async () => run(rowBook(store, await store.read())));
  return {
    write: (expected, row) => edit(book => book.write(expected, row)),
    check: (id, input) => edit(check.bind(null, id, structuredClone(input))),
    expire: (id, now) => edit(({ rows, save }) => {
      const row = rows.get(id);
      if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
        return save([{ ...row, state: 'expired', resolution: row.default }]);
    }),
    stop: (id, replyId, reply) => edit(async ({ rows, save, stageOnce }) => {
      const task = rows.get(id);
      const proof = shadow && structuredClone(await shadow.checkedReply?.(id, replyId));
      let key, digest;
      if (shadow) {
        if (task?.kind !== 'task' || typeof reply !== 'string') throw Error('unbound shadow reply');
        digest = hash(JSON.stringify(reply));
        if (!proof || proof.task !== id || proof.reply !== replyId || proof.digest !== digest ||
            ![proof.project, proof.lead, proof.turn, proof.model, proof.policy, proof.config]
              .every(value => typeof value === 'string' && value) ||
            !Array.isArray(proof.records) || !Array.isArray(proof.receipts)) throw Error('unbound shadow reply');
        key = [proof.project, proof.lead, id, 'judge', proof.turn, replyId];
        const previous = task.judgments?.find(item => isDeepStrictEqual(item.key, key));
        if (previous && previous.digest !== digest) throw Error('reply changed');
        if (previous && !isDeepStrictEqual(previous.proof, proof)) throw Error('evidence changed');
        if (previous) return structuredClone({ ...previous.result, hold: previous.result.hold, correction: null });
      }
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
        if (stageOnce(entries, incident(task, proof ? [...key, index] : [replyId, index], { state, index, span: reply })) && held) hold ||= 'HOLD';
      }
      const result = { resolved: [...resolved], hold, correction: entries.some(entry => entry.state === 'unresolved') ? 'Record a disposition for captured candidates.' : null };
      if (proof) entries.push({ ...task, hold, judgments: [...task.judgments ?? [], { key, digest, proof, reply, result }] });
      else if (hold !== task.hold) entries.push({ ...task, hold });
      if (entries.length) await save(entries);
      return proof ? structuredClone(result) : result;
    }),
    act(id, actionId, input, native) {
      const snapshot = structuredClone(input);
      return edit(async ({ rows, save }) => {
        const task = rows.get(id);
        if (task?.kind !== 'task') throw Error('task unavailable');
        const actions = task.actions ?? [];
        const action = actions.find(action => action.id === actionId);
        const digest = hash(JSON.stringify(snapshot));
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
