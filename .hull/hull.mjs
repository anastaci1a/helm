import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash, randomUUID, verify } from 'node:crypto';
import { createRequire } from 'node:module';

const { Marked } = createRequire(import.meta.url)('marked');
const markdown = new Marked({ gfm: true, extensions: [{
  name: 'displayMath', level: 'block', start: source => source.indexOf('$$'),
  tokenizer(source) {
    const match = /^\$\$\n([\s\S]*?)\n\$\$(?:\n|$)/.exec(source);
    if (match) return { type: 'displayMath', raw: match[0], text: match[1] };
  },
}] });

const slug = text => text.toLowerCase().replace(/<[^>]*>/g, '').replace(/\[([^\]]*)\]\([^)]*\)/g, '$1')
  .replace(/[^\p{L}\p{N}_\-\s]/gu, '').replace(/ /g, '-');
function localTarget(file, href) {
  const [location, hash] = href.split('#'), decoded = decodeURIComponent(location.split('?')[0]);
  if (/[\\\0]/.test(decoded)) throw new Error('invalid local path');
  const target = !decoded ? file : decoded.startsWith('/') ? path.posix.normalize(decoded).slice(1) || '.'
    : path.posix.join(path.posix.dirname(file), decoded);
  return { target, hash: hash ? decodeURIComponent(hash) : '' };
}
const markdownPage = file => /\.(md|markdown|mdown|mkd|mkdn|mkdown)$/i.test(file);
const scoreFile = '.hull/score.json', mapFile = '.hull/map.toml';
const boundaryFields = ['commands', 'config', 'deps', 'public', 'uses'];
const quoted = /"(?:[^"\\\n]|\\(?:["\\bfnrt]|u[0-9a-fA-F]{4}))*"/.source;
const section = '\\[components\\.([a-z][a-z0-9_-]*)\\]';
const assignment = '([a-z]+)[ \\t]*=[ \\t]*(' + quoted + '|\\[(?:' + quoted + '|[\\s,])*\\]|\\d+)';
const mapRow = new RegExp('^(?:' + section + '|' + assignment + ')[ \\t]*(?:\\n|$)');
const textList = (value, accepts = Boolean) => Array.isArray(value) && value.every(item =>
  typeof item === 'string' && item.trim() === item && item.length > 0 && !/[\x00-\x1f]/.test(item) && accepts(item));
const count = value => Number.isSafeInteger(value) && value >= 0;
const relative = file => typeof file === 'string' && !/[\x00-\x1f\\]/.test(file) &&
  file.split('/').every(piece => piece && piece !== '.' && piece !== '..');
const pattern = value => relative(value) && value.split('/').every((piece, index, pieces) =>
  !piece.includes('*') || piece === '*' || (piece === '**' && index === pieces.length - 1));
function parseMap(source, files, migration) {
  const uncomment = token => token.startsWith('#') ? '' : token;
  let input = source.replace(/\r\n/g, '\n').replace(/"(?:[^"\\\n]|\\.)*"|#[^\n]*/g, uncomment).trim();
  const components = Object.create(null), top = Object.create(null);
  let table = top;
  while (input) {
    const [match, name, key, value] = mapRow.exec(input) ?? [];
    if (!match) throw new Error('unsupported map syntax near ' + JSON.stringify(input.split('\n')[0]));
    if (name && Object.hasOwn(components, name)) throw new Error('duplicate component ' + name);
    if (key && Object.hasOwn(table, key)) throw new Error('duplicate map key ' + key);
    if (name) table = components[name] = Object.create(null);
    else table[key] = JSON.parse(value.replace(/,\s*\]$/, ']'));
    input = input.slice(match.length).trimStart();
  }
  assert(Object.keys(top).every(key => key === 'docs' && textList(top.docs, pattern)), 'invalid legacy docs declaration');
  assert(Object.keys(components).length, 'map needs at least one component');
  const lists = ['names', ...boundaryFields], lineTypes = ['production', 'tests'];
  const fields = ['role', 'paths', 'budget', 'productionbudget', 'page', 'nonhandwritten', ...lineTypes, ...lists];
  const declaredProduction = Object.values(components).flatMap(component => component.production ?? []);
  for (const [name, component] of Object.entries(components)) {
    const { role, paths, budget, productionbudget, page } = component;
    assert(Object.keys(component).every(key => fields.includes(key)) &&
      textList([role]) && (migration || /^[a-z][a-z0-9-]*$/.test(role)) &&
      textList(paths, pattern) && paths.length && count(budget ?? productionbudget) &&
      (budget === undefined || productionbudget === undefined) &&
      lists.every(key => !Object.hasOwn(component, key) || textList(component[key])) &&
      (page === undefined || (relative(page) && markdownPage(page))), 'invalid map fields for component ' + name);
    for (const field of lineTypes) {
      if (migration) component[field] ??= migration[name]?.[field] ?? [];
      assert(textList(component[field], pattern) && (migration || !component[field].some(glob => addsCoverage(paths, glob))),
        'invalid ' + field + ' paths for component ' + name);
    }
    if (component.nonhandwritten !== undefined) assert(textList(component.nonhandwritten, file =>
      relative(file) && matches(paths, file) && files.get(file)?.bytes), 'invalid nonhandwritten paths for component ' + name);
    for (const key of ['deps', 'public', 'uses', 'nonhandwritten']) if (component[key]) component[key] = new Set(component[key]);
  }
  return { components, declaredProduction };
}
function pathsAgree(left, right, relation = 'contains') {
  const a = left.split('/'), b = right.split('/');
  for (let index = 0; index < Math.min(a.length, b.length); index++) {
    const x = a[index], y = b[index];
    if (x === '**') return true;
    if (y === '**' && relation !== 'literal') return relation === 'overlaps';
    if (x !== y && x !== '*' && !(y === '*' && relation === 'overlaps')) return false;
  }
  return a.length === b.length;
}
const matches = (patterns, value, relation = 'literal') => patterns.some(glob => pathsAgree(glob, value, relation));
function addsCoverage(previous, glob) {
  while (!matches(previous, glob, 'contains')) {
    // A recursive tail covers one segment and all deeper tails.
    const level = glob.slice(0, -1);
    if (!glob.endsWith('**') || !matches(previous, level, 'contains')) return true;
    glob = level + '/**';
  }
  return false;
}

const git = (root, args, encoding = 'utf8', input) => execFileSync('git', args, {
  cwd: root, encoding, input, maxBuffer: 64 * 1024 * 1024, stdio: ['pipe', 'pipe', 'pipe'],
});
const digestOf = file => file.digest ??= createHash('sha256').update(file.bytes).digest('hex');
const blob = (mode, bytes) => mode === '120000'
  ? { mode, link: bytes.toString('utf8'), linkHash: 'link:' + digestOf({ bytes }) }
  : { mode, bytes };
function inventory(root, tree, strictPaths = false) {
  const decoder = strictPaths && new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
  const list = (...args) => (decoder ? decoder.decode(git(root, args, null)) : git(root, args)).split('\0').filter(Boolean);
  const files = new Map(), blobs = [], names = new Set();
  for (const row of tree ? list('ls-tree', '-rz', tree) : list('ls-files', '-z', '--stage')) {
    const tab = row.indexOf('\t'), file = row.slice(tab + 1);
    const [mode, second, third] = row.slice(0, tab).split(' ');
    const oid = tree ? third : second;
    if (mode === '160000') files.set(file, { mode, gitlink: oid });
    else if (tree) blobs.push([mode, oid, file]);
    else names.add(file);
  }
  if (tree && blobs.length) {
    // Read raw blobs so checkout filters and export attributes cannot change the measurement.
    const body = git(root, ['cat-file', '--batch'], null, blobs.map(([, oid]) => oid).join('\n') + '\n');
    let start = 0;
    for (const [mode, oid, file] of blobs) {
      const end = body.indexOf(10, start);
      const size = Number(body.toString('ascii', start, end).split(' ')[2]);
      if (!count(size) || size >= body.length - end) throw new Error('unreadable Git blob ' + oid);
      files.set(file, blob(mode, body.subarray(end + 1, end + 1 + size)));
      start = end + size + 2;
    }
  } else if (!tree) {
    for (const file of list('ls-files', '-z', '--others', '--exclude-standard')) names.add(file);
    for (const file of [...names.difference(files)].sort()) {
      const absolute = path.join(root, file);
      const stat = fs.lstatSync(absolute, { throwIfNoEntry: false });
      if (stat?.isSymbolicLink()) files.set(file, blob('120000', fs.readlinkSync(absolute, { encoding: 'buffer' })));
      else if (stat?.isFile() && fs.realpathSync(absolute) === absolute)
        files.set(file, blob(stat.mode & 0o100 ? '100755' : '100644', fs.readFileSync(absolute)));
    }
  }
  return files;
}
const regularFile = (file, value) => value || assert.fail('expected a regular file at ' + file);
const text = (files, file) => regularFile(file, files.get(file)?.bytes).toString('utf8');
const contentId = file => file?.bytes ? digestOf(file) : file?.gitlink ?? file?.linkHash;
const fileId = file => file && file.mode + ':' + contentId(file);
const union = (before, after) => new Set([...(before?.keys() ?? []), ...after.keys()]);
const lines = bytes => bytes.includes(0) ? 0 : bytes.reduce(
  (total, byte) => total + Number(byte === 10), Number(bytes.length > 0 && bytes.at(-1) !== 10));
function boundaries(entries, components, report) {
  const claims = new Map(), paths = [];
  const duplicate = report('duplicateOwners'), issue = report('structure'), reach = report('reachIns');
  for (const [owner, component] of entries) {
    for (const [kind, values] of [['role', [component.role]], ['command', component.commands],
      ['config', component.config], ['name', component.names]]) for (const value of values ?? []) {
      const key = kind + ':' + value;
      const owners = claims.get(key) ?? new Set();
      if (owners.has(owner)) issue('duplicate_' + kind, value, 'repeated claim', [owner]);
      owners.add(owner);
      claims.set(key, owners);
    }
    for (const glob of new Set(component.paths)) {
      for (const [other, prior] of paths) if (other !== owner && pathsAgree(glob, prior, 'overlaps'))
        duplicate('overlapping_paths', [prior, glob], undefined, [other, owner]);
      paths.push([owner, glob]);
    }
  }
  for (const [name, owners] of claims) if (owners.size > 1 && !name.startsWith('name:'))
    duplicate('duplicate_' + name.split(':')[0], name, [...owners].join(', '), owners);
  const unverified = (owner, detail) => issue('unverified_coverage', detail, undefined, [owner]);
  for (const [caller, component] of entries) {
    for (const field of boundaryFields) if (!component[field]) unverified(caller, 'missing ' + field);
    for (const dep of component.deps ?? []) if (!components[dep]) unverified(caller, 'unknown dependency ' + dep);
    for (const name of union(component.public, component.uses ?? [])) {
      const owners = claims.get(name);
      const owner = owners?.size === 1 && !name.startsWith('role:') && owners.values().next().value;
      if (component.public?.has(name) && owner !== caller) unverified(caller, 'unowned public name ' + name);
      if (!component.uses?.has(name)) continue;
      if (!owner) unverified(caller, 'unresolved use ' + name);
      else if (caller !== owner && ((component.deps && !component.deps.has(owner)) ||
        components[owner].public?.has(name) === false))
        reach('reach_in', [caller, name], 'owner ' + owner, [caller, owner]);
    }
  }
}
function structure(files, components, entries, ownersOf, add) {
  const totals = new Map(entries.map(([name]) => [name, { total: 0, production: 0, tests: 0 }]));
  for (const [file, { bytes }] of files) {
    const owners = ownersOf(file);
    if (!owners.length) add('unmapped_file', file);
    if (owners.length > 1) add('duplicate_path', file, owners.join(', '));
    if (!owners.length || !bytes || file === scoreFile) continue;
    const length = lines(bytes);
    for (const name of owners) {
      const { production, tests } = components[name], counts = totals.get(name);
      const isProduction = matches(production, file), isTest = matches(tests, file);
      if (isProduction && isTest) throw new Error('overlapping production and test paths for ' + name + ': ' + file);
      if (!components[name].nonhandwritten?.has(file)) counts.total += length;
      if (isProduction || isTest) counts[isProduction ? 'production' : 'tests'] += length;
    }
  }
  for (const [name, { budget, productionbudget }] of entries) {
    const { total, production, tests } = totals.get(name);
    const used = budget === undefined ? production : total, limit = budget ?? productionbudget;
    if (used > limit) add('budget_overrun', name, used + ' lines > ' + limit, [name]);
    if (tests > production) add('test_proportion', name, tests + ' test lines > ' + production + ' production lines', [name]);
  }
  return totals;
}

const words = text => text.replace(/\[([^\]]+)\]\([^)]*\)/g, '$1').replace(/<[^>]*>/g, '').match(/\S+/g)?.length ?? 0;
function prose(content, tokens, report) {
  function limit(text, size, label) {
    const length = words(text);
    if (length >= size) report(label + ' has ' + length + ' words: ' + text.slice(0, 70));
  }
  function visit(token) {
    const { type, text } = token;
    if (type === 'paragraph') limit(text, 60, 'paragraph');
    if (type === 'list') for (const item of token.items) limit(item.text, 30, 'bullet');
    if (type === 'table') for (const cell of token.rows.flat()) limit(cell.text, 60, 'table cell');
    if (type === 'blockquote') token.tokens.forEach(visit);
    if (type === 'code' && /[=∇∈]/.test(text) && (!token.lang || token.lang === 'text'))
      report('mathematical code block needs display LaTeX');
  }
  (tokens ?? markdown.lexer(content)).forEach(visit);
  if (/\x60[^\x60\n]*(?:\s=\s|∈|∇)[^\x60\n]*\x60/.test(content)) report('inline formula needs display LaTeX');
}
function references(source, tokens) {
  const refs = markdown.walkTokens(tokens, ({ type, href, text }) => type === 'link' || type === 'image'
    ? [{ href, image: type === 'image', alt: text }] : []);
  for (const [tag] of source.matchAll(/<(?:a|img|source|video)\b[^>]*?\b(?:href|src|poster)=["'][^"']+["'][^>]*>/g))
    for (const [, href] of tag.matchAll(/\b(?:href|src|poster)=["']([^"']+)["']/g))
      refs.push({ href, image: tag.startsWith('<img'), alt: /\balt=["']([^"']*)/.exec(tag)?.[1] });
  return refs;
}
function splitPage(source) {
  const header = /^(---\r?\n)([\s\S]*?)^(---(?:\r?\n|$))/m.exec(source);
  if (header?.index !== 0) return { meta: '', body: source };
  const [full, open, meta, close] = header;
  return { open, meta, close, body: source.slice(full.length) };
}
function resolve(files, dirs, target) {
  let at = '.', hops = 0;
  const parts = target.split('/').reverse();
  while (parts.length) {
    const part = parts.pop();
    if (!dirs.has(at)) return;
    if (!part || part === '.') continue;
    at = path.posix.join(at, part);
    if (at === '..') return;
    const link = files.get(at)?.link;
    if (link === undefined) continue;
    if (!link || link.includes('\uFFFD') || link.startsWith('/') || ++hops > 40) return;
    at = path.posix.dirname(at);
    parts.push(...link.split('/').reverse());
  }
  if (files.get(at)?.bytes || dirs.has(at)) return at;
}
function docLinks(files, dirs, file, refs, readPage, add) {
  for (const { href, image, alt } of refs) {
    if (image && !alt?.trim()) add('image lacks description');
    if (/^(?:https?:|mailto:)/.test(href)) continue;
    try {
      const { target, hash } = localTarget(file, href);
      const real = !/[\x00-\x1f\\]/.test(target) && resolve(files, dirs, target);
      if (!real) add('missing local target ' + href);
      else if (hash && markdownPage(target) && !readPage(real).anchors.has(hash))
        add('missing fragment ' + href);
    } catch {
      add('invalid local link ' + href);
    }
  }
}
function freshness(files, file, meta) {
  const rows = meta.split(/(?<=\n)/);
  const keys = Map.groupBy(rows.keys(), index => /^(hull_files|hull_hash)[ \t]*:/.exec(rows[index])?.[1]);
  const starts = keys.get('hull_files'), hashes = keys.get('hull_hash') ?? [];
  if (!starts) return null;
  const [index] = starts, inputs = [];
  assert(starts.length === 1 && hashes.length <= 1 && /^hull_files:[ \t]*\r?\n$/.test(rows[index]),
    'expected one hull_files block list and at most one hull_hash');
  for (const row of rows.slice(index + 1)) {
    if (/^\s*(?:#|$)/.test(row)) continue;
    if (/^(?!\s|-(?:\s|$)).+?:(?:\s|$)/.test(row)) break;
    const item = /^ *-[ \t]+(.+?)\s*$/.exec(row);
    if (!item) throw new Error('expected a file path on each hull_files list row');
    inputs.push(item[1].startsWith('"') ? JSON.parse(item[1]) : item[1]);
  }
  if (!inputs.length) throw new Error('hull_files requires at least one path');
  const hash = createHash('sha256');
  for (const input of [...new Set(inputs)].sort()) {
    assert(relative(input) && input !== file && files.get(input)?.bytes, 'invalid or missing described file ' + input);
    hash.update(JSON.stringify([input, digestOf(files.get(input))]) + '\n');
  }
  return { line: 'hull_hash: ' + hash.digest('hex'), rows, index: hashes[0] ?? rows.length };
}
function documentation(files, entries, ownersOf, add) {
  const claims = new Set(entries.map(([, component]) => component.page));
  for (const [name, { page }] of entries) if (!files.get(page)?.bytes) add('missing_page', name, page, [name]);
  const cache = new Map(), dirs = new Set(['.']);
  for (const file of files.keys()) for (let dir = path.posix.dirname(file); !dirs.has(dir); dir = path.posix.dirname(dir))
    dirs.add(dir);
  function readPage(file) {
    if (cache.has(file)) return cache.get(file);
    const { meta, body } = splitPage(text(files, file)), tokens = markdown.lexer(body);
    const headings = tokens.filter(token => token.type === 'heading');
    const groups = Map.groupBy(headings, token => slug(token.text));
    const anchors = new Set([...groups].flatMap(([id, group]) => group.map((_, i) => i ? id + '-' + i : id)));
    return cache.set(file, { meta, body, tokens, headings, anchors, refs: references(body, tokens) }).get(file);
  }
  for (const file of union(dirs, files).values().filter(markdownPage)) {
    if (!files.get(file)?.bytes) { add('link', file, 'expected regular Markdown source'); continue; }
    if (!claims.has(file) && !ownersOf(file).length) add('orphan_page', file);
    const { meta, body, tokens, headings, refs } = readPage(file);
    const content = body.replace(/\r\n/g, '\n').replace(/<!--[\s\S]*?-->/g, '');
    prose(content, content === body ? tokens : null, detail => add('prose', file, detail));
    if (headings.filter(h => h.depth === 1).length !== 1) add('prose', file, 'expected one H1');
    for (let i = 1; i < headings.length; i++) if (headings[i].depth > headings[i - 1].depth + 1)
      add('prose', file, 'skipped heading level: ' + headings[i].text);
    docLinks(files, dirs, file, refs, readPage, detail => add('link', file, detail));
    try {
      const stamp = freshness(files, file, meta);
      if (stamp && stamp.rows[stamp.index]?.trimEnd() !== stamp.line)
        add('stale_page', file, 'missing or mismatched hull_hash');
    } catch (error) { add('stale_page', file, error.message); }
  }
}
function checkLoosening(before, after, fail) {
  const prior = Object.values(before.components), priorPaths = prior.flatMap(component => component.paths);
  function checkCoverage(globs, baseline, message) {
    for (const glob of globs) if (addsCoverage(baseline, glob)) fail(message + glob);
  }
  for (const [name, component] of Object.entries(after.components)) {
    const previous = before.components[name];
    if (previous) {
      if (component.productionbudget !== undefined) checkCoverage(previous.production, component.production, name + ' drops production path ');
      checkCoverage(component.production, previous.production, name + ' adds production path ');
      checkCoverage(previous.tests, component.tests, name + ' drops test path ');
    }
    for (const file of component.nonhandwritten ?? []) if (!previous?.nonhandwritten?.has(file))
      fail(name + ' adds nonhandwritten path ' + file);
    checkCoverage(component.paths, previous?.paths ?? priorPaths, name + ' adds path ');
  }
}
function moves(before, after) {
  function* uniqueChanges(files, other) {
    for (const [id, paths] of Map.groupBy(files.keys(), file => contentId(files.get(file))))
      if (paths.length === 1 && !other.has(paths[0])) yield [id, paths[0]];
  }
  const old = new Map(uniqueChanges(before, after));
  return new Map(uniqueChanges(after, before).filter(([id]) => old.has(id)).map(([id, file]) => [file, old.get(id)]));
}
function measure(files, map, facts, moved = new Map(), record) {
  const entries = Object.keys(map.components).sort().map(name => [name, map.components[name]]);
  const ownersOf = file => entries.filter(([, component]) => matches(component.paths, file)).map(([name]) => name);
  const totals = { structure: 0, docs: 0, duplicateOwners: 0, reachIns: 0, components: entries.length };
  const findings = Object.create(null);
  const report = category => (kind, subject, detail, owners) => {
    if (totals[category] !== null) totals[category]++;
    if (kind === 'unverified_coverage') totals.reachIns = null;
    const rule = category + '/' + kind;
    const identity = rule + ' ' + JSON.stringify([
      owners ? [...new Set(owners)].sort() : ownersOf(subject), owners ? subject : moved.get(subject) ?? subject,
    ]);
    findings[identity] = (findings[identity] ?? 0) + 1;
    record?.(rule, JSON.stringify(subject), detail ?? '');
  };
  boundaries(entries, map.components, report);
  const components = structure(files, map.components, entries, ownersOf, report('structure'));
  documentation(files, entries, ownersOf, report('docs'));
  Object.assign(facts, { totals, findings });
  return components;
}
function atomicWrite(file, content) {
  const current = fs.lstatSync(file, { throwIfNoEntry: false });
  if (current) regularFile(file, current.isFile());
  const temp = file + '.' + randomUUID() + '.tmp';
  try {
    fs.writeFileSync(temp, content, { flag: 'wx', mode: current ? current.mode & 0o777 : 0o666 });
    if (current) fs.chmodSync(temp, current.mode & 0o777);
    fs.renameSync(temp, file);
  } finally {
    fs.rmSync(temp, { force: true });
  }
}
function stampPages(root, files, requested) {
  requested.map(file => {
    if (!markdownPage(file) || !files.get(file)?.bytes) throw new Error('expected a maintained Markdown page: ' + file);
    const { open, meta, close, body } = splitPage(text(files, file));
    const stamp = freshness(files, file, meta);
    if (!stamp) throw new Error('no hull_files list in ' + file);
    stamp.rows[stamp.index] = stamp.line + (open.endsWith('\r\n') ? '\r\n' : '\n');
    return [path.join(root, file), open + stamp.rows.join('') + close + body];
  }).forEach(([file, content]) => atomicWrite(file, content));
}

function main(verb, tail, receipt) {
  const options = new Map(), pages = [], tokens = tail.values();
  for (const arg of tokens) {
    if (arg.startsWith('--')) {
      const { value } = tokens.next();
      assert(['--root', '--state', '--base'].includes(arg) && value && !value.startsWith('--') && !options.has(arg),
        'invalid option ' + arg);
      options.set(arg, value);
    } else pages.push(arg);
  }
  const ref = options.get('--base'), alternate = options.get('--state');
  assert(['check', 'init', 'stamp'].includes(verb) && (verb === 'stamp') === Boolean(pages.length) &&
    (!alternate || verb === 'init') && (!ref || verb === 'check'),
    'usage: hull.mjs check [--base REF] | init [--state DIR] | stamp PAGE... (each accepts --root DIR)');
  const repo = fs.realpathSync(git(path.resolve(options.get('--root') ?? '.'), ['rev-parse', '--show-toplevel']).trim());
  if (receipt) receipt.checker = digestOf({ bytes: fs.readFileSync(new URL(import.meta.url)) });
  const head = receipt && (git(repo, ['rev-parse', '--revs-only', 'HEAD^{commit}']).trim() || null);
  const target = ref ? git(repo, ['rev-parse', '--verify', '--quiet', '--end-of-options', ref + '^{commit}']).trim() : head;
  const base = target ? (receipt.base.tree = git(repo, ['rev-parse', target + '^{tree}']).trim()) : null;
  const tree = ref && (receipt.candidate.tree = git(repo, ['merge-tree', '--write-tree', target, head]).trim());
  const state = path.resolve(alternate ?? path.join(repo, '.hull')), stateMap = path.join(state, 'map.toml');
  if (!tree && !alternate && fs.realpathSync(state) !== state) throw new Error('.hull must be a project directory');
  const files = inventory(repo, tree, Boolean(receipt)), before = base && inventory(repo, base, true);
  const candidate = receipt?.candidate ?? {};
  if (receipt) {
    if (before) receipt.paths = [...union(before, files)].filter(file => fileId(before.get(file)) !== fileId(files.get(file))).sort();
    if (receipt.paths?.length === 0) candidate.tree ??= base;
    for (const [snapshot, file] of [[receipt.base, before?.get(mapFile)], [candidate, files.get(mapFile)]])
      if (file?.bytes) snapshot.map = digestOf(file);
  }
  // Init records score findings. A malformed map fails validation before the baseline write.
  if (alternate) regularFile(stateMap, fs.lstatSync(stateMap).isFile());
  const map = parseMap(alternate ? fs.readFileSync(stateMap, 'utf8') : text(files, mapFile), files);
  if (verb === 'stamp') return stampPages(repo, files, pages);
  if (before && !before.has(mapFile) && before.has(scoreFile)) throw new Error('accepted tree lacks ' + mapFile);
  const priorMap = before?.has(mapFile) && parseMap(text(before, mapFile), before, map.components);
  const previous = priorMap && measure(before, priorMap, receipt.base);
  const current = measure(files, map, candidate, previous ? moves(before, files) : undefined, record);
  if (!receipt) {
    const coverage = candidate.totals.reachIns === null ? 'unverified' : 'declared';
    record('COVERAGE ' + coverage + '\nSCORE ' + JSON.stringify(candidate.totals));
    return atomicWrite(path.join(state, 'score.json'),
      JSON.stringify({ ...candidate.totals, identities: candidate.findings }, null, 2) + '\n');
  }
  if (candidate.totals.reachIns === null) process.exitCode = 1;
  if (!previous) return;
  receipt.deltas = Object.fromEntries([...union(previous, current)].sort().map(name => {
    const before = previous.get(name) ?? {}, after = current.get(name) ?? {};
    return [name, Object.fromEntries(['total', 'production', 'tests'].map(key => [key, (after[key] ?? 0) - (before[key] ?? 0)]))];
  }));
  const fail = message => { record(message); process.exitCode = 1; };
  const policy = component => component?.budget ?? (component ? 'production:' + component.productionbudget : null);
  const changes = Object.keys(receipt.deltas).map(name => [name, policy(priorMap.components[name]), policy(map.components[name])])
    .filter(([, old, next]) => old !== next);
  if (changes.length) {
    const edge = receipt.budget = { parent: target, candidate: head, tree, checker: receipt.checker, changes };
    const tag = 'hull-budget/' + target + '/' + head;
    const note = git(repo, ['tag', '-l', tag, '--format=%(objecttype) %(*objectname) %(contents:subject)']).trim();
    const [, tagged, signature, body] = /^tag (\S+) (\S+) (.+)$/.exec(note) ?? [];
    const prefix = JSON.stringify(edge) + ' ', key = process.env.HULL_REVIEW_KEY;
    if (tree && tagged === head && key && body.startsWith(prefix) && body.slice(prefix.length).trim() &&
      verify(null, Buffer.from(body), key, Buffer.from(signature, 'base64'))) record('Hull-Budget: ' + tag + ' ' + note);
    else fail('LOOSENED budget requires signed review');
  }
  for (const [name, { production, tests }] of current) {
    const cap = map.components[name].productionbudget;
    if (cap !== undefined && (production > cap || tests > production)) fail('LOOSENED production budget contract ' + name);
  }
  const mapOnly = receipt.base.map !== candidate.map &&
    !receipt.paths.some(file => file !== mapFile && file !== scoreFile &&
      matches(priorMap.declaredProduction, file) && contentId(before.get(file)) !== contentId(files.get(file)));
  checkLoosening(priorMap, map, message => fail('LOOSENED ' + message));
  for (const [identity, amount] of Object.entries(candidate.findings)) {
    const limit = receipt.base.findings[identity] ?? 0;
    if (amount > limit) fail((limit ? 'INCREASED ' : 'NEW ') + identity + ' ' + limit + ' -> ' + amount);
  }
  for (const [category, value] of Object.entries(candidate.totals)) {
    const limit = receipt.base.totals[category];
    if (value === null || limit === null) continue;
    if (value > limit) fail('REGRESSION ' + category + ' ' + limit + ' -> ' + value);
    if (mapOnly && value < limit && ['duplicateOwners', 'reachIns', 'components'].includes(category))
      fail('LOOSENED ' + category + ' ' + limit + ' -> ' + value + ' without changing implementation');
  }
  if (candidate.tree && receipt.base.totals.reachIns !== null && candidate.totals.reachIns !== null)
    receipt.verdict = process.exitCode ? 'fail' : 'pass';
}

const [verb = 'check', ...tail] = process.argv.slice(2);
const snapshot = () => ({ tree: null, map: null, findings: null, totals: null });
const receipt = verb === 'check' && {
  checker: null, base: snapshot(), candidate: snapshot(), paths: null, deltas: null,
  verdict: 'unknown', diagnostics: [],
};
const record = receipt ? (...parts) => receipt.diagnostics.push(parts.join(' ').trimEnd()) : console.log;
try {
  main(verb, tail, receipt);
} catch (error) {
  const message = error.stderr?.toString().trim() || error.stdout?.toString().trim() || error.message;
  if (receipt) receipt.diagnostics.push(message);
  else console.error(message);
  process.exitCode = 1;
}
if (receipt) console.log(JSON.stringify(receipt));
