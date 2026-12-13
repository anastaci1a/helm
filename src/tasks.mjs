// Task-list manager (part 2): the owner book and the engine every verb runs in (authenticate, lock, stage,
// fence, rename, sync, deadlines), legacy import, peer books and the row rules for promise, question and
// decision rows. Verbs: read, write (every row but task rows), hold, release, expire. `as(part, rule)` hands
// a part only its book members and context keys; its `save` may change only the task-row fields `owners`
// gives it and insert only incident rows, and every other change goes through `write` and its row rules.
// Seams: check's reservation-head binding and deadline are launch state the engine hosts, a check conflict
// reads as a busy book, and `read` derives a defect's holder from launch fields, read-only. Imports only
// core.
import { basename, join } from 'node:path';
import {
  closeSync,
  constants,
  fstatSync,
  fsync,
  lstatSync,
  openSync,
  readFile,
  readdirSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFile,
} from 'node:fs';
import { promisify, isDeepStrictEqual as same } from 'node:util';
import { randomUUID } from 'node:crypto';
import {
  abandoned,
  approved,
  bootstrap,
  busy,
  checkedEvidence,
  conflict,
  digest,
  expired,
  fileIdentity,
  hash,
  headChanged,
  inode,
  integer,
  judgeBinding,
  locked,
  ordered,
  plain,
  reference,
  regular,
  requireThat,
  scopeOf,
  settled,
  sha256,
  taskShape,
  text,
  unavailable,
  unknownHost,
  valid,
  withFile,
} from './core.mjs';
const retries = [expired, busy, unknownHost];
const budgets = {
  write: 300,
  expire: 300,
  hold: 300,
  release: 300,
  read: 500,
  check: 500,
  stop: 500,
  file: 500,
  judge: 1000,
  act: 1000,
};
const questionShape = { opened: Number.isFinite, default: value => value !== undefined };
const bookName = key => 'book-' + hash(key) + '.json';
const bookNames = root => new Set(readdirSync(root).filter(name => /^book-.+\.json$/.test(name)));
async function peerBooks(root, owners, own, load, names) {
  const files = new Set(names),
    books = [];
  for (const [key, { tasks }] of owners) {
    const file = bookName(key);
    files.delete(file);
    if (key === own) continue;
    try {
      books.push(...validateBook(await load(join(root, file)), JSON.parse(key), tasks).rows);
    } catch {
      return;
    }
  }
  return files.size ? undefined : books;
}
const boundTask = row => (row.kind === 'task' ? row.id : row.parent);
const recordIdentity = row =>
  text(row?.id) &&
  text(row.kind) &&
  row.id.length <= 120 &&
  row.id.match(reference)?.[0] === row.id &&
  row.id.startsWith(row.kind + ':') &&
  (row.kind !== 'question' || settled(row) === (row.resolution !== undefined));
// Who may change a task-row field through a part's `save`; `write` keeps every owned field but `state`, which
// its rules check.
const owners = {
  __proto__: null,
  actions: ['launch'],
  shadow: ['launch'],
  judgments: ['steering'],
  holder: ['tasks'],
  approver: [],
  hold: ['tasks', 'steering'],
  state: ['launch'],
};
const protectedFields = Object.keys(owners).filter(key => key !== 'state');
const allowed = (part, row, prior) =>
  row.kind === 'task'
    ? prior?.kind === 'task' &&
      Object.keys({ ...prior, ...row }).every(
        key => same(prior[key], row[key]) || owners[key]?.includes(part),
      )
    : prior
      ? part === 'tasks'
      : row.kind === 'incident';
// What each part's verbs receive: its book members and its context keys.
const parts = {
  launch: [
    'rows records stageOnce save write',
    'head authority peers fence renew barrier cwd signal condition trace',
  ],
  tasks: ['rows save cas read write', ''],
  steering: ['rows stageOnce save', 'registered rosterAt judgeAt importHeld barrier condition'],
};
const pick = (value, names) =>
  Object.fromEntries(
    names
      .split(' ')
      .filter(Boolean)
      .map(name => [name, value[name]]),
  );
// The rule for every row but task rows, which launch's `taskRow` checks.
const rowRule = (row, prior, actor, root) =>
  requireThat(
    row.kind !== 'task' &&
      root &&
      (row.parent === undefined || row.parent === actor.task) &&
      (row.owner === undefined || row.owner === actor.worker),
  );
/** The actor's view of its owner book: its rows, insert-once staging, compare-and-set and checked writes. */
function rowBook({ rows: records, revision, owner }, actor, publish) {
  const owned = row => boundTask(row) === actor.task;
  const rows = new Map(records.filter(owned).map(row => [row.id, row]));
  const stageOnce = (entries, row) =>
    !rows.has(row.id) && !entries.some(entry => entry.id === row.id) && entries.push(row);
  const cas = expected => requireThat(expected === revision, 'revision conflict');
  async function save(entries, final) {
    const inserted = entries.filter(row => !rows.has(row.id));
    for (const row of entries) rows.set(row.id, { ...row, revision: revision + 1 });
    records = [
      ...records.map(row => (owned(row) ? rows.get(row.id) : row)),
      ...inserted.map(row => rows.get(row.id)),
    ];
    await publish({ owner, revision: revision + 1, rows: records }, final);
    return ++revision;
  }
  /** Reads one row; an open defect promise reports its current holder. */
  function read(id) {
    const row = rows.get(id);
    if (!valid({ kind: 'promise', type: 'defect', state: 'open' }, row)) return row;
    const holder =
      records.findLast(
        task => task.kind === 'task' && task.declaration.defects?.[actor.task]?.[id] === true,
      ) ?? rows.get(actor.task);
    if (holder.id === actor.task && row.owner && row.owner !== holder.owner) return row;
    const { refused, grants } = holder.shadow ?? {};
    const relinquished =
      (holder.id !== actor.task &&
        (refused || (grants?.length && grants.every(grant => grant.receipt?.kind === 'no-effect')))) ||
      ['closed', 'dropped'].includes(holder.state) ||
      holder.actions?.some(action => action.grant && action.plan?.kind === 'retire' && !abandoned(action));
    return { ...row, owner: relinquished ? actor.lead : holder.owner };
  }
  /** Writes one row of the actor's task under its kind's rule; a signed review promotes a ready task. */
  function write(expected, row, successor, rule) {
    cas(expected);
    requireThat(recordIdentity(row), 'invalid record identity');
    const prior = rows.get(row.id),
      root = rows.get(actor.task);
    if (row.owner && row.owner !== actor.worker && row.owner === read(row.id)?.owner) row.owner = prior.owner;
    const isTask = row.kind === 'task';
    rule(row, prior, actor, root, records);
    if (row.kind === 'promise') {
      const { type, state, artifact } = row;
      const changed = key => !same(prior?.[key], row[key]);
      requireThat(type == null || typeof type === 'string' || !changed('type'));
      if ([prior?.type, type].includes('defect') && ['type', 'state', 'artifact'].some(changed)) {
        requireThat(actor.role === 'lead' || (!prior && state === 'open'));
        requireThat(
          state === 'open' ||
            (sha256(artifact) &&
              rows
                .values()
                .some(
                  review =>
                    approved(root, review) && review.defect === row.id && review.artifact === artifact,
                )),
        );
      }
    }
    requireThat(
      protectedFields.every(key => !Object.hasOwn(row, key) || same(row[key], prior?.[key])),
      'protected record field',
    );
    const signed = row.kind === 'decision' && row.state === 'approved';
    const approver = signed ? actor.subject : undefined;
    requireThat(
      signed
        ? ['lead', 'reviewer'].includes(actor.role) &&
            actor.approval === digest([expected, row]) &&
            approved(root, { ...row, approver })
        : actor.role !== 'reviewer' && !prior?.approver,
      'approval requires a bound signer',
    );
    requireThat(!settled(prior) && (!settled(row) || (row.state === 'answered' && actor.role === 'lead')));
    if (row.kind === 'question' && !valid(questionShape, row))
      throw Error('question needs opening time and default');
    if (prior?.kind === 'question')
      requireThat(
        row.opened === prior.opened &&
          same(row.default, prior.default) &&
          (row.deadline === prior.deadline || row.deadline > (prior.deadline ?? prior.opened + 1800000)),
        'question terms are frozen',
      );
    if (row.deadline !== undefined && !Number.isFinite(row.deadline))
      throw Error('deadline must be a finite timestamp');
    if (row.deadline > row.opened + 1800000 && !row.reason?.trim())
      throw Error('extended deadline needs a reason');
    const entry = {
      ...row,
      ...(!isTask && { parent: actor.task }),
      ...Object.fromEntries(protectedFields.map(key => [key, prior?.[key]])),
      approver,
      hold: prior?.holder || actor.role !== 'lead' ? prior?.hold : row.hold,
    };
    if (
      successor !== undefined ||
      (prior?.kind === 'promise' && prior.every !== undefined && row.state === 'closed')
    ) {
      const { every, deadline, state } = prior ?? {},
        now = actor.now;
      const next = {
        ...prior,
        id: successor,
        deadline: deadline + every * Math.max(1, 1 + Math.floor((now - deadline) / every)),
      };
      requireThat(
        state === 'open' &&
          row.kind === 'promise' &&
          row.state === 'closed' &&
          integer(every) &&
          every > 0 &&
          ordered(now, next.deadline) &&
          now < next.deadline &&
          recordIdentity(next) &&
          !rows.has(successor),
        'invalid recurrence',
      );
      return save([entry, next]);
    }
    return save(
      signed && row.result && root.state === 'ready' ? [entry, { ...root, state: 'reviewed' }] : [entry],
    );
  }
  return { rows, records, stageOnce, save, read, write, cas };
}
function directory(path, identity) {
  const stat = lstatSync(path);
  requireThat(
    stat.isDirectory() && realpathSync(path) === path && same(identity, fileIdentity(stat)),
    'registered directory unavailable',
  );
}
const writeStage = promisify(writeFile);
const readBook = promisify(readFile);
const syncFd = fd =>
  new Promise((resolve, reject) => fsync(fd, error => (error ? reject(error) : resolve())));
async function replace(rootFd, path, value, cut, commit) {
  const target = join('/proc/self/fd', String(rootFd), basename(path));
  const temporary = target + '.' + randomUUID() + '.tmp';
  const fd = openSync(
    temporary,
    constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW,
    0o600,
  );
  let installed = false;
  try {
    await writeStage(fd, JSON.stringify(value));
    cut?.(path, 'write');
    await syncFd(fd);
    cut?.(path, 'file-sync');
    const identity = fileIdentity(fstatSync(fd));
    await commit(() => {
      renameSync(temporary, target);
      installed = true;
      return { fd, identity };
    });
  } finally {
    if (!installed) {
      closeSync(fd);
      rmSync(temporary, { force: true });
    }
  }
  cut?.(path, 'rename');
  try {
    await syncFd(rootFd);
  } catch (error) {
    return error;
  }
  cut?.(path, 'directory-sync');
}
function validateBook(book, owner, tasks) {
  const rows = book?.rows;
  requireThat(
    plain(book) &&
      same(book.owner, owner) &&
      integer(book.revision) &&
      Array.isArray(rows) &&
      rows.every(row => recordIdentity(row) && integer(row.revision) && row.revision <= book.revision),
    'invalid owner book',
  );
  const roots = new Map(rows.filter(row => row.kind === 'task').map(row => [row.id, row]));
  requireThat(
    [...roots.values()].every(row => row.parent === undefined && valid(taskShape, row)),
    'invalid task root',
  );
  requireThat(
    new Set(rows.map(row => JSON.stringify([boundTask(row), row.id]))).size === rows.length &&
      rows.every(
        row =>
          roots.has(boundTask(row)) && roots.get(boundTask(row)).owner === tasks.get(boundTask(row))?.worker,
      ),
    'ambiguous owner book',
  );
  return book;
}
function importBook(legacy, owner, registration, judgeAt) {
  requireThat(
    integer(legacy?.revision) && Array.isArray(legacy.rows) && legacy.rows.every(recordIdentity),
    'invalid legacy revision',
  );
  let held = false;
  const rows = legacy.rows.map(row => {
    const binding = registration.binding(row),
      { task, approver } = binding ?? {};
    requireThat(
      same([binding?.project, binding?.lead], owner) &&
        registration.tasks.has(task) &&
        (row.kind === 'task'
          ? row.id === task && row.parent === undefined
          : row.parent === undefined || row.parent === task),
      'unverified legacy owner',
    );
    requireThat(
      row.kind !== 'decision' ||
        row.state !== 'approved' ||
        (text(approver) && (row.approver === undefined || row.approver === approver)),
      'unverified legacy approval',
    );
    const actions = row.actions?.map(action => {
      const grant = binding.action?.(action);
      requireThat(
        grant == null ||
          (Array.isArray(grant) &&
            grant.length === 6 &&
            grant[5] != null &&
            grant[1] === registration.tasks.get(task).worker &&
            grant[2] === action.input?.kind &&
            [grant[0], grant[3], grant[4]].every(text) &&
            action.digest === digest(action.input)),
        'unverified legacy grant',
      );
      return { ...action, grant: grant ?? null };
    });
    const pins = new Map(),
      judgments = row.judgments?.map(entry => {
        const { proof, reply, digest: replyHash } = entry,
          grant = binding.judgment?.(entry);
        const [project, lead] = owner,
          { config, turn, reply: replyId } = proof ?? {};
        requireThat(
          row.kind === 'task' &&
            text(row.owner) &&
            text(grant) &&
            (entry.grant === undefined || entry.grant === grant) &&
            entry.claim === undefined &&
            entry.outcome === undefined &&
            [turn, replyId].every(text) &&
            same(entry.key, [project, lead, task, 'judge', turn, replyId]) &&
            typeof reply === 'string' &&
            digest(reply) === replyHash &&
            checkedEvidence(
              proof,
              judgeBinding({ project, lead, task, turn, cut: config }, replyId, row.owner, judgeAt(config)),
              replyHash,
            ),
          'unverified legacy judgment',
        );
        held ||= (pins.get(turn) ?? config) !== config;
        pins.set(turn, config);
        return { ...entry, grant };
      });
    return {
      ...row,
      ...(row.kind !== 'task' && { parent: task }),
      ...(approver && row.kind === 'decision' && { approver }),
      ...(actions && { actions }),
      ...(judgments && { judgments }),
    };
  });
  return { book: validateBook({ owner, revision: legacy.revision, rows }, owner, registration.tasks), held };
}
const roles = new Map(
  Object.entries({
    lead: 'read write check expire act release file',
    worker: 'read write act',
    reviewer: 'write',
    hook: 'expire stop',
    scheduler: 'check expire',
    replay: 'act judge',
    operator: 'hold release',
  }).map(([role, verbs]) => [role, verbs.split(' ')]),
);
function enrolled(entries) {
  const owners = new Map(
    [...entries].map(([key, entry]) => {
      const { binding, offlineImport, ...data } = entry;
      return [key, { ...entry, ...structuredClone(data) }];
    }),
  );
  const projects = new Map();
  for (const [key, { aliases, cwd, cut, roster }] of owners) {
    const owner = JSON.parse(key);
    requireThat(
      Array.isArray(owner) &&
        owner.length === 2 &&
        owner.every(text) &&
        aliases.has(cwd) &&
        sha256(cut) &&
        sha256(roster),
      'invalid owner registration',
    );
    for (const alias of aliases.values()) {
      const directoryKey = JSON.stringify(alias),
        [project] = owner;
      requireThat(
        !projects.has(directoryKey) || projects.get(directoryKey) === project,
        'ambiguous project registration',
      );
      projects.set(directoryKey, project);
    }
  }
  return owners;
}
/** Opens the engine for one host and credential; every verb is one bounded book transaction. */
export function engine(host, credential) {
  const { root } = host,
    [identity, lock] = structuredClone([host.identity, host.lock]);
  const lockPath = join(root, 'helm.lock');
  enrolled(host.owners);
  const pinned = () => {
    directory(root, identity);
    withFile(lockPath, constants.O_NONBLOCK, fd => {
      const stat = fstatSync(fd);
      requireThat(regular(stat) && same(lock, fileIdentity(stat)), 'host lock replaced');
    });
  };
  // Runs one verb inside its deadline and traces lateness; `settle` maps check's outcome to a launch reason.
  const enter = async (verb, run, settle) => {
    const start = performance.now();
    const deadline = Math.min(
      start + budgets[verb],
      host.deadline?.() ?? Infinity,
      verb === 'check' ? (host.checkDeadline?.() ?? Infinity) : Infinity,
    );
    const abort = new AbortController(),
      { signal } = abort,
      trace = {};
    const context = {
      deadline,
      signal,
      trace,
      timely() {
        if (signal.aborted || performance.now() >= deadline) throw expired;
      },
    };
    let timer;
    const timeout = new Promise(resolve => {
      timer = setTimeout(
        () => {
          if (!context.committed) {
            abort.abort();
            resolve(expired);
          }
        },
        Math.floor(deadline - performance.now()) - 1,
      );
    });
    let result = await Promise.race([run(context), timeout])
      .catch(error => {
        if (retries.includes(error) || error === headChanged) return error;
        if (verb === 'check' && error.message === conflict) return busy;
        throw error;
      })
      .finally(() => clearTimeout(timer));
    const elapsed = performance.now() - start,
      late = elapsed >= deadline - start;
    if (late && !context.committed) result = expired;
    if (retries.includes(result)) trace.disposition = result.description;
    if (late || Object.keys(trace).length) {
      try {
        host.trace?.(verb, { ...trace, late, elapsed });
      } catch {}
    }
    if (settle) return settle(result, trace, late);
    if (!trace.disposition) return result;
    if (verb === 'judge') return unavailable;
    if (verb !== 'act') throw Error(result.description + '; retry');
  };
  const retry = async ({ timely }, run, allowed = () => true) => {
    for (;;) {
      try {
        return await run();
      } catch (error) {
        timely();
        if ((error !== busy && error.message !== conflict) || !allowed()) throw error;
        await new Promise(resolve => setImmediate(resolve));
      }
    }
  };
  // One book transaction: authenticate, pin root and book, run the verb, publish under the lock and fence.
  const edit = async (verb, input, run, context) => {
    const { signal, timely, trace } = context;
    timely();
    const snapshot = structuredClone(input),
      version = host.version?.(),
      pins = new Map();
    if (!text(version) && !integer(version)) throw unknownHost;
    const authenticate = () => host.authenticate(credential, signal);
    const actor = structuredClone(await authenticate());
    timely();
    requireThat(roles.get(actor?.role)?.includes(verb) && text(actor.subject));
    const checking = verb === 'check',
      authority = host.reservations;
    const current = () => authority === host.reservations && authority.current();
    let head;
    if (checking) {
      const [id, request] = snapshot;
      requireThat(
        id === actor.task &&
          actor.observation === digest(request ?? null) &&
          (!request || actor.role === 'lead'),
      );
      if (!(authority?.root === root && same([authority.identity, authority.lock], [identity, lock])))
        throw headChanged;
      const { owners, ...decision } = current() ?? {};
      if (!(owners instanceof Map)) throw headChanged;
      head = { owners: enrolled(owners), decision: structuredClone(decision), names: bookNames(root) };
    }
    const registrations = head?.owners ?? enrolled(host.owners);
    const owner = scopeOf(actor).slice(0, 2),
      ownerKey = JSON.stringify(owner);
    const registration = registrations.get(ownerKey),
      task = registration?.tasks.get(actor.task);
    requireThat(
      scopeOf(actor).every(text) &&
        text(task?.worker) &&
        actor.worker === task.worker &&
        (actor.role !== 'lead' || actor.subject === actor.lead) &&
        (!['worker', 'hook'].includes(actor.role) || actor.subject === actor.worker),
    );
    const cwd = actor.cwd ?? registration.cwd;
    requireThat(registration.aliases.has(cwd));
    directory(cwd, registration.aliases.get(cwd));
    pinned();
    const { cut, roster, history } = registration,
      active = !checking && bootstrap(root, cut, roster);
    const rosterAt = config => (config === cut ? roster : history?.get(config));
    const judgeAt = config =>
      config === cut ? active.judge : bootstrap(root, config, rosterAt(config)).judge;
    const path = join(root, bookName(ownerKey));
    const rootFd = openSync(root, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_DIRECTORY);
    let committed = false,
      durable,
      gate;
    const verify = (until = Infinity) => {
      requireThat(same(inode(root), identity) && same(inode(lockPath), lock), 'root or lock changed');
      requireThat(version === host.version(), conflict);
      if (head) {
        const { owners, ...decision } = current() ?? {};
        if (!same(head, { owners, decision, names: bookNames(root) })) throw headChanged;
      }
      for (const [file, pin] of pins) {
        if (performance.now() >= until) throw expired;
        requireThat(same(inode(file), pin?.identity), conflict);
      }
    };
    const live = async () => {
      requireThat(same(actor, await authenticate()));
      timely();
    };
    const load = async file => {
      pins.set(file, undefined);
      const fd = openSync(file, constants.O_NOFOLLOW | constants.O_NONBLOCK);
      const stat = fstatSync(fd);
      pins.set(file, { fd, identity: fileIdentity(stat) });
      requireThat(regular(stat), 'unverified file');
      return JSON.parse(await readBook(fd));
    };
    const boundary = async run => {
      await live();
      return locked(
        lockPath,
        lock,
        until => {
          verify(until);
          const reason = gate?.();
          timely();
          if (performance.now() >= until) throw expired;
          if (reason) throw reason;
          run?.();
        },
        signal,
      );
    };
    const publish = async (next, final = verb !== 'act' && verb !== 'judge') => {
      await host.beforeWrite?.(signal);
      timely();
      const prior = pins.get(path);
      const error = await replace(rootFd, path, next, host.cut, rename =>
        boundary(() => {
          pins.set(path, rename());
          committed = true;
          if (final) context.committed = true;
        }),
      ).finally(() => {
        if (prior && pins.get(path) !== prior) closeSync(prior.fd);
      });
      durable = !error;
      if (error) trace.syncError = error.message;
    };
    try {
      requireThat(same(identity, fileIdentity(fstatSync(rootFd))), 'registered directory unavailable');
      let book,
        importHeld = false;
      try {
        book = validateBook(await load(path), owner, registration.tasks);
      } catch (error) {
        if (error.code !== 'ENOENT' || !registration.offlineImport) throw error;
        requireThat(
          (actor.role === 'lead' && verb === 'read') || (verb === 'stop' && actor.enrollment === 'shadow'),
        );
        ({ book, held: importHeld } = importBook(
          await registration.offlineImport(),
          owner,
          registration,
          judgeAt,
        ));
        requireThat(
          importHeld === (verb === 'stop'),
          importHeld ? 'legacy book held: judge binding changed' : undefined,
        );
        if (!importHeld) await publish(book);
      }
      const result = await run(snapshot, rowBook(book, actor, publish), actor, live, {
        registered: task.protocol,
        head,
        cwd,
        rosterAt,
        judgeAt,
        importHeld,
        signal,
        authority,
        condition: Object.freeze({ version, deadline: context.deadline }),
        renew: async settle => {
          const result = await retry(context, () => edit(verb, snapshot, settle, context));
          committed = true;
          return result;
        },
        trace,
        peers: () => peerBooks(root, registrations, ownerKey, load, head.names),
        fence: (check, idle) => {
          gate = check;
          if (idle) return boundary();
        },
        barrier: async () => {
          if (durable === false) throw unknownHost;
          try {
            if (!durable) await syncFd(rootFd);
          } catch (error) {
            trace.syncError = error.message;
            throw unknownHost;
          }
          durable = true;
          await live();
          verify();
        },
      });
      if (!committed) {
        await live();
        verify();
        timely();
      }
      return result;
    } finally {
      for (const pin of pins.values()) if (pin) closeSync(pin.fd);
      closeSync(rootFd);
    }
  };
  const transaction = (verb, input, run) => enter(verb, context => edit(verb, input, run, context));
  /** Returns the engine scoped to one part: its book members and context, and saves of fields it owns. */
  const as = (part, rule) => {
    const [members, keys] = parts[part];
    const wrap = run => (input, book, actor, live, context) =>
      run(
        input,
        pick(
          {
            ...book,
            write: rule && ((...args) => book.write(...args, rule)),
            save: (entries, final) => {
              requireThat(
                entries.every(row => allowed(part, row, book.rows.get(row.id))),
                'protected record field',
              );
              return book.save(entries, final);
            },
          },
          members,
        ),
        actor,
        live,
        pick({ ...context, renew: settle => context.renew(wrap(settle)) }, keys),
      );
    return {
      enter,
      retry,
      edit: (verb, input, run, context) => edit(verb, input, wrap(run), context),
      transaction: (verb, input, run) => transaction(verb, input, wrap(run)),
    };
  };
  return { as };
}
/** Returns the task-list verbs over its scoped engine. */
export function tasks(e) {
  const { transaction } = e.as('tasks', rowRule);
  return {
    /** Reads one row; an open defect promise reports its current holder. */
    read: id => transaction('read', id, (id, book) => book.read(id)),
    /** Writes one non-task row of the actor's task. */
    write: (expected, row, successor) =>
      transaction('write', [expected, row, successor], (input, book) => book.write(...input)),
    /** Holds the actor's task with a reason. */
    hold: (expected, reason) =>
      transaction('hold', [expected, reason], ([expected, reason], { rows, save, cas }, actor) => {
        cas(expected);
        const task = rows.get(actor.task);
        requireThat(task && text(reason) && (!task.holder || task.holder === actor.subject));
        return save([{ ...task, hold: reason, holder: actor.subject }]);
      }),
    /** Releases a hold; an operator hold needs its holder. */
    release: expected =>
      transaction('release', expected, (expected, { rows, save, cas }, actor) => {
        cas(expected);
        const task = rows.get(actor.task);
        requireThat(
          task?.hold &&
            (task.holder
              ? task.holder === actor.subject && actor.role === 'operator'
              : actor.role === 'lead'),
        );
        return save([{ ...task, hold: undefined, holder: undefined }]);
      }),
    /** Expires an open question at its deadline to its default. */
    expire: (id, now) =>
      transaction('expire', [id, now], ([id, now], { rows, save }, actor) => {
        requireThat(id === actor.action && Number.isFinite(now) && now === actor.now);
        const row = rows.get(id);
        if (row?.kind === 'question' && row.state === 'open' && now >= (row.deadline ?? row.opened + 1800000))
          return save([{ ...row, state: 'expired', resolution: row.default }]);
      }),
  };
}
