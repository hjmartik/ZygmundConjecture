// SPDX-License-Identifier: Apache-2.0
// Keep the compiler's (module, declaration) identity until every use is resolved.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [objects, comparator, output] = process.argv.slice(2);
if (!output) throw Error('Usage: node collect-navigation.mjs ILEAN_ROOT COMPARATOR_ROOT OUTPUT.gz');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const manifest = fs.readFileSync(path.join(root, 'verification/SOURCE-MANIFEST.json'));
const inventory = JSON.parse(manifest).sha256;
const files = Object.keys(inventory).sort();
const declarations = [];
const identities = new Map();
const spans = files.map(() => []);
const uses = [];
const snippets = files.map(() => ({}));

function read(file) {
  const project = file.startsWith('lean/');
  const rel = file.slice(project ? 5 : 'verification/comparator/'.length, -5);
  const module = rel.replaceAll('/', '.');
  const source = fs.readFileSync(path.join(root, file), 'utf8');
  if (hash(source) !== inventory[file]) throw Error('Source checksum mismatch: ' + file);
  const info = JSON.parse(fs.readFileSync(path.join(project ? objects : comparator, rel + '.ilean')));
  if (info.module !== module || info.version !== 5) throw Error('Unexpected Lean reference format: ' + file);
  const lines = source.split('\n');
  const offsets = [];
  let offset = 0;
  for (const line of lines) { offsets.push(offset); offset += line.length + 1; }
  return {module, info, lines, offsets};
}

function writtenName(lines, range, name) {
  const [line, start, last, end] = range;
  if (line !== last || end <= start) return false;
  const token = lines[line].slice(start, end).replace(/^_root_\.|^\./, '');
  return token && (name === token || name.endsWith('.' + token));
}

for (const [f, file] of files.entries()) {
  const {module, info, lines, offsets} = read(file);
  const ids = new Map();
  identities.set(module, ids);
  function add(name, range, kind) {
    if (ids.has(name) || !writtenName(lines, range, name)) return;
    const [line, start, , end] = range;
    const privatePrefix = '_private.' + module + '.';
    const isPrivate = name.startsWith(privatePrefix);
    const display = isPrivate ? name.slice(privatePrefix.length).replace(/^\d+\./, '') : name;
    const id = declarations.length;
    ids.set(name, id);
    declarations.push([display, f, line + 1, kind, Number(isPrivate)]);
    spans[f].push([offsets[line] + start, offsets[line] + end, id]);
    uses.push([]);
  }
  for (const [name, range] of Object.entries(info.decls)) {
    const [, , , , line, start] = range;
    const kind = /(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)\s*$/.exec(lines[line].slice(0, start))?.[1];
    add(name, range.slice(4), kind || 'declaration');
  }
  for (const [key, ref] of Object.entries(info.references)) {
    const id = JSON.parse(key).c;
    if (id?.m !== module || !ref.definition || ids.has(id.n)) continue;
    const parent = ids.get(id.n.slice(0, id.n.lastIndexOf('.')));
    add(id.n, ref.definition, declarations[parent]?.[3] === 'structure' ? 'field' : 'declaration');
  }
}
for (const [f, file] of files.entries()) {
  const {module, info, lines, offsets} = read(file);
  for (const [key, ref] of Object.entries(info.references)) {
    const target = JSON.parse(key).c;
    const id = target && identities.get(target.m)?.get(target.n);
    if (id == null) continue;
    const recordedLines = new Map();
    for (const range of ref.usages) {
      if (!writtenName(lines, range, target.n)) continue;
      const [line, start, , end] = range;
      spans[f].push([offsets[line] + start, offsets[line] + end, id]);
      if (!recordedLines.has(line)) {
        const row = [f,line+1,[]];
        recordedLines.set(line,row);
        uses[id].push(row);
        snippets[f][line+1] = lines[line].trim();
      }
      const owner = identities.get(module).get(range[4]);
      const owners = recordedLines.get(line)[2];
      if (owner !== undefined && !owners.includes(owner)) owners.push(owner);
    }
  }
  // A token can carry several elaboration records. Offer the action only
  // when the visible range resolves to one declaration.
  const ranges = spans[f].sort((a,b) => a[0]-b[0] || a[1]-b[1] || a[2]-b[2]);
  const unique = [];
  for (let i = 0; i < ranges.length;) {
    const first = ranges[i++];
    let end = first[1], ambiguous = false;
    while (i < ranges.length && ranges[i][0] < end) {
      const next = ranges[i++];
      if (next.some((v,j) => v !== first[j])) ambiguous = true;
      end = Math.max(end, next[1]);
    }
    if (!ambiguous) unique.push(first);
  }
  spans[f] = unique;
}
fs.writeFileSync(output, gzipSync(JSON.stringify({manifest:hash(manifest),files,declarations,spans,uses,snippets}), {level:9}));
console.log(declarations.length + ' named declarations in ' + files.length + ' files');
