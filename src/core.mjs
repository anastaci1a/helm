// Shared core: value predicates, hashing, the retry and abort symbols, host lock and file primitives, the
// bootstrap format, the judge binding and the row predicates two parts read. Imports no part.
import { closeSync, constants, fstatSync, lstatSync, openSync, readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { join } from 'node:path';
import { once } from 'node:events';
import { isDeepStrictEqual as same } from 'node:util';
import { spawn } from 'node:child_process';
export const unknownHost = Symbol('unknown-host');
export const expired = Symbol('deadline expired');
export const busy = Symbol('book busy');
export const conflict = 'revision conflict';
export const unavailable = { unavailable: true };
export async function locked(path, identity, run, signal) {
  if (signal?.aborted) throw expired;
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  const worker = run === undefined;
  let status;
  try {
    const stat = fstatSync(fd);
    requireThat(
      (worker ? stat.isDirectory() : regular(stat)) && same(identity, fileIdentity(stat)),
      'host lock replaced',
    );
    const child = spawn('flock', ['-xn', '-E', '75', '3'], {
      signal,
      stdio: ['ignore', 'ignore', 'ignore', fd],
    });
    [status] = await once(child, 'exit').catch(error => {
      throw signal?.aborted ? expired : error;
    });
    if (signal?.aborted) throw expired;
    // Reserve 2 ms for rename and unlock.
    if (status === 0) return worker ? () => closeSync(fd) : run(performance.now() + 23);
    requireThat(status === 75, 'host lock unavailable');
    if (!worker) throw busy;
  } finally {
    if (!worker || status !== 0) closeSync(fd);
  }
}
export const reference = /\b(task|promise|question|decision|incident):[\w-]+(?:\.[\w-]+)*/g;
export const hash = bytes => createHash('sha256').update(bytes).digest('hex');
export const digest = (value, replacer) => hash(JSON.stringify(value, replacer));
export const plain = value => value != null && Object.getPrototypeOf(value) === Object.prototype;
export const canonical = (_, value) =>
  plain(value)
    ? Object.fromEntries(
        Object.keys(value)
          .sort()
          .map(key => [key, value[key]]),
      )
    : value;
export const text = value => typeof value === 'string' && Boolean(value);
// A task's report folder under the workspace, from its frozen issue and name; the `agent` level grants
// the template.
export const reportTemplate = 'feedback/issues/ISSUE-NAME',
  reportFolder = ({ issue, name } = {}) =>
    text(issue) &&
    text(name) &&
    /^\d+$/.test(issue) &&
    /^[a-z0-9][\w.-]*$/i.test(name) &&
    reportTemplate.replace('ISSUE', issue).replace('NAME', name);
export const requireThat = (allowed, message = 'scope unavailable') => {
  if (!allowed) throw Error(message);
};
const states = 'declared running ready reviewed landed closed paused dropped'.split(' ');
export const ordered = (...values) =>
  values.every((value, i) => Number.isFinite(value) && (i === 0 || values[i - 1] <= value));
export const positive = value => Number.isFinite(value) && value > 0;
export const valid = (shape, value) =>
  Object.entries(shape).every(([key, rule]) =>
    typeof rule === 'function' ? rule(value?.[key]) : rule === value?.[key],
  );
export const taskShape = { declaration: Boolean, state: state => states.includes(state) };
export const windowSeconds = { five_hour: 18000, seven_day: 604800 };
export const assigned = (plan, { session, generation }) =>
  text(session) && text(generation) && valid({ session, generation, allocation: text }, plan);
export const sha256 = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
export const incident = (task, identity, evidence) => ({
  id: 'incident:' + hash(JSON.stringify([task.id, ...identity])),
  kind: 'incident',
  parent: task.id,
  owner: task.owner,
  state: 'unresolved',
  ...evidence,
});
export const approved = (task, decision) =>
  decision?.kind === 'decision' &&
  decision.parent === task.id &&
  text(decision.approver) &&
  decision.state === 'approved' &&
  same(decision.declaration, task.declaration);
export const halted = availability => ['stopped', 'saved', 'archived'].includes(availability);
// A task whose every grant ended with no effect never ran: it holds neither its report folder nor defects.
export const voided = ({ shadow }) =>
  shadow?.grants?.length > 0 && shadow.grants.every(grant => grant.receipt?.kind === 'no-effect');
export const settled = row => row?.kind === 'question' && ['answered', 'expired'].includes(row.state);
export const scopeOf = ({ project, lead, task }) => [project, lead, task];
const nativeValue = (proof, { key, grant, digest }) =>
  same(proof?.key, key) && same(proof.grant, grant) && proof.digest === digest ? proof.value : undefined;
export const receive = async (receipt, binding) =>
  nativeValue(structuredClone(typeof receipt?.then === 'function' ? await receipt : receipt), binding);
export const fileIdentity = ({ dev, ino }) => [dev, ino];
export const regular = stat => stat.isFile() && stat.nlink === 1;
export function withFile(path, flags, run) {
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | flags);
  try {
    return run(fd);
  } finally {
    closeSync(fd);
  }
}
const read = (path, expectedHash) =>
  withFile(path, constants.O_NONBLOCK, fd => {
    requireThat(regular(fstatSync(fd)), 'unverified file');
    const bytes = readFileSync(fd);
    requireThat(hash(bytes) === expectedHash, 'bootstrap digest changed');
    return JSON.parse(bytes);
  });
export const inode = path => {
  const stat = lstatSync(path, { throwIfNoEntry: false });
  return stat && fileIdentity(stat);
};
export const fields = (value, schema) =>
  plain(value) && Object.keys(value).every(key => Object.hasOwn(schema, key)) && valid(schema, value);
export const integer = value => Number.isSafeInteger(value) && value >= 0;
const pace = {
  baseline: value => ordered(0, value, 100),
  gross: value => value === undefined || ordered(0, value),
  edges: value =>
    Array.isArray(value) &&
    value.every(Number.isFinite) &&
    (value.length === 2 ||
      (value.length === 5 &&
        positive(value[2]) &&
        value[0] <= value[1] &&
        value[3] <= 0 &&
        value[4] >= 0 &&
        value.slice(0, 2).every(Number.isSafeInteger))),
  until: integer,
  cycle: text,
};
const accountPolicy = {
  windows: value =>
    plain(value) &&
    Object.entries(value).every(([name, row]) => Object.hasOwn(windowSeconds, name) && fields(row, pace)),
};
const configSchema = {
  slots: value => integer(value) && value > 0,
  stallSeconds: integer,
  accounts: value =>
    plain(value) &&
    Object.entries(value).every(([id, row]) => /^[\w-]+:[\w-]+$/.test(id) && fields(row, accountPolicy)),
};
export function bootstrap(root, cut, roster) {
  requireThat(sha256(cut) && sha256(roster), 'unbound bootstrap');
  const value = read(join(root, 'bootstrap-' + cut), cut);
  requireThat(
    fields(value, {
      roster,
      policy: value => fields(value, configSchema),
      judge: value => fields(value, { model: sha256, policy: sha256 }),
    }),
    'invalid bootstrap policy',
  );
  return value;
}
export const judgeBinding = ({ project, lead, task, turn, cut }, reply, issuer, judge) => ({
  project,
  lead,
  task,
  turn,
  reply,
  issuer,
  config: cut,
  ...judge,
});
export const checkedEvidence = (proof, binding, replyHash) =>
  valid(binding, proof) &&
  proof.digest === replyHash &&
  Array.isArray(proof.records) &&
  proof.records.every(
    row => Array.isArray(row) && row.length === 3 && text(row[0]) && integer(row[1]) && sha256(row[2]),
  ) &&
  Array.isArray(proof.receipts) &&
  proof.receipts.every(sha256);
export const headChanged = Symbol();
