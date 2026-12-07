// Build the static source browser's index from Lean and Verso build products.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { gzipSync } from 'node:zlib';
import { colors } from './highlight.mjs';
import { upstreamTarget } from './upstream.mjs';
import { readNotationIndex, notationLinks } from './notation-links.mjs';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [objects, literate, revision, output] = process.argv.slice(2);
if (process.argv.length !== 6 || !/^[a-f0-9]{40}$/.test(revision)) throw Error('Usage: node tools/site/index-source.mjs ILEAN_ROOT VERSO_JSON_ROOT PUBLIC_COMMIT OUTPUT.gz');
const read = file => JSON.parse(fs.readFileSync(file, 'utf8'));
const inventory = read(path.join(root, 'verification/SOURCE-MANIFEST.json')).sha256;
const files = Object.keys(inventory).sort();
const modules = new Map();
const definitions = new Map();
const locations = new Map();
const targets = [];
const upstream = [];
const upstreamIds = new Map();
function externalTarget(id) {
  const url = upstreamTarget(id);
  if (!url) return undefined;
  // Several declarations can begin on the same source line.
  const record = [url, id.n ?? null];
  const key = JSON.stringify(record);
  if (!upstreamIds.has(key)) { upstream.push(record); upstreamIds.set(key, -upstream.length); }
  return upstreamIds.get(key);
}
function target(file, line) {
  const key = file + ':' + line;
  if (!locations.has(key)) { locations.set(key, targets.length); targets.push([file,line]); }
  return locations.get(key);
}
const stats = {modules:0, sourceLinks:0, upstreamLinks:0, coloredSpans:0, tips:0, typed:0, documented:0, steps:0, completed:0, unmatched:[]};
function readRefs(name) {
  const rel = name.replaceAll('.', '/') + '.ilean';
  const primary = path.join(objects,rel);
  const info = read(fs.existsSync(primary) ? primary : path.join(literate,'comparator',rel));
  if (info.version !== 5 || info.module !== name) throw Error('Unexpected Lean reference format: ' + name);
  return info;
}
for (const [i,file] of files.entries()) {
  const name = file.slice(file.startsWith('lean/') ? 5 : 'verification/comparator/'.length, -5).replaceAll('/', '.');
  if (modules.has(name)) throw Error('Ambiguous module ' + name);
  modules.set(name,i);
  const info = readRefs(name);
  for (const [key, ref] of Object.entries(info.references)) {
    const id = JSON.parse(key).c;
    if (id?.m === name && ref.definition) definitions.set(key,target(i,ref.definition[0]+1));
  }
  // Some generated declarations only have a declaration range (e.g. structure projections).
  for (const [decl,range] of Object.entries(info.decls)) {
    const key = JSON.stringify({c:{m:name,n:decl}});
    if (!definitions.has(key)) definitions.set(key,target(i,range[4]+1));
  }
}
// These printed notations still require the matching declaration from Lean's reference table.
const numericNotation = new Map([
  ['ℕ','Nat'], ['ℤ','Int'], ['ℚ','Rat'], ['ℝ','Real'], ['ℂ','Complex'],
  ['ℝ≥0','NNReal'], ['ℝ≥0∞','ENNReal']
]);
const notation = readNotationIndex();
const entries = [];
for (const [name,i] of modules) {
  const file = files[i];
  const source = fs.readFileSync(path.join(root,file),'utf8');
  if (createHash('sha256').update(source).digest('hex') !== inventory[file]) throw Error('Source differs from inventory: ' + file);
  const lines = source.split('\n');
  const starts = [];
  let len = 0;
  for (const line of lines) { starts.push(len); len += line.length + 1; }
  const info = readRefs(name);
  const local = [];
  const external = [];
  function add(range,to) {
    const [line,col,last,end] = range;
    if (line !== last || col === end) return;
    if (col < 0 || !lines[line] || end > lines[line].length) throw Error('Invalid Lean source range: ' + file);
    (to < 0 ? external : local).push([starts[line]+col,starts[line]+end,to]);
  }
  for (const [key,ref] of Object.entries(info.references)) {
    const to = definitions.get(key);
    if (to !== undefined) {
      for (const r of ref.usages) add(r,to);
    } else {
      const id = JSON.parse(key).c;
      if (!id?.n || modules.has(id.m) || !ref.usages.length) continue;
      // Retain a written identifier. Macro-expanded names can cover wider source ranges.
      const direct = ref.usages.filter(([row,col,last,end]) => {
        if (row !== last) return false;
        const spelling = lines[row].slice(col,end).replace(/^\./,'');
        return spelling.length > 0 && (spelling === id.n || id.n.endsWith('.' + spelling) || numericNotation.get(spelling) === id.n);
      });
      if (!direct.length) continue;
      const dest = externalTarget(id);
      if (dest !== undefined) for (const r of direct) add(r,dest);
    }
  }
  for (const [mod] of info.directImports) {
    const to = modules.has(mod) ? target(modules.get(mod),1) : externalTarget({m:mod});
    if (to === undefined) continue;
    // Restrict the link to the module name in its source import directive.
    const ln = lines.findIndex(l => l.trim().match(/^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)/)?.[1] === mod);
    if (ln >= 0) {
      const col = lines[ln].indexOf(mod);
      add([ln,col,ln,col+mod.length],to);
    }
  }
  for (const [start, end, id] of notationLinks(source, notation[file])) {
    const to = externalTarget(id);
    if (to === undefined) throw Error('Missing pinned source location for ' + id.n);
    external.push([start, end, to]);
  }
  function unambiguous(intervals) {
    intervals.sort(([a,b,t],[c,d,u]) => a-c || b-d || t-u);
    const selected = [];
    for (let k=0;k<intervals.length;) {
      const first=intervals[k++]; let end=first[1], unique=true;
      while (k<intervals.length && intervals[k][0]<end) {
        const next=intervals[k++]; end=Math.max(end,next[1]);
        if (next.some((v,j)=>v!==first[j])) unique=false;
      }
      if (unique) selected.push(first);
    }
    return selected;
  }
  const localLinks = unambiguous(local);
  let localAt = 0;
  const externalLinks = unambiguous(external).filter(([start,end]) => {
    while (localAt < local.length && local[localAt][1] <= start) localAt++;
    return localAt === local.length || local[localAt][0] >= end;
  });
  const links = [...localLinks, ...externalLinks].sort((a,b) => a[0] - b[0]);
  const doc=read(path.join(literate,name+'.json'));
  if (doc.module!==name) throw Error('Wrong Verso module: ' + name);
  const {spans,unmatched,semantic}=colors(source,doc);
  for (const issue of unmatched) stats.unmatched.push([name, ...issue]);
  let previousEnd = 0;
  for (const [start, end] of spans) {
    if (start < previousEnd || end <= start || end > source.length) {
      throw Error('Verso token range differs from source: ' + name + ' at ' + start);
    }
    previousEnd = end;
  }
  entries.push({sha256:inventory[file], colors:spans, links, semantic:semantic.packed, stepLines:semantic.stepLines});
  for (const [key, count] of Object.entries(semantic.counts)) stats[key] += count;
  stats.upstreamLinks += externalLinks.length;
  stats.sourceLinks += localLinks.length;
  stats.coloredSpans += spans.filter(span => span[2]).length;
  stats.modules++;
}
const data=gzipSync(JSON.stringify({version:2,revision,files,targets,upstream,entries}),{level:9});
fs.writeFileSync(output+'.tmp', data);fs.renameSync(output+'.tmp',output);
console.log(JSON.stringify(stats));
