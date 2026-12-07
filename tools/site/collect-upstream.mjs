// Resolve upstream declarations against the interfaces and sources used for this release.
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {gzipSync} from 'node:zlib';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [objects, comparator, mathlib, sysroot] = process.argv.slice(2);
if (!sysroot) throw Error('Usage: node collect-upstream.mjs PROJECT_ILEANS COMPARATOR_ILEANS MATHLIB_CHECKOUT LEAN_SYSROOT');
const read = file => JSON.parse(fs.readFileSync(file));
const pins = read(path.join(root, 'verification/inputs/PIN.json'));
const version = execFileSync(path.join(sysroot, 'bin/lean'), ['--githash'], {encoding:'utf8'}).trim();
const commit = execFileSync('git', ['-C', mathlib, 'rev-parse', 'HEAD'], {encoding:'utf8'}).trim();
if (version !== pins.lean_revision || commit !== pins.mathlib_revision) throw Error('Upstream revisions differ from the release');
execFileSync('git',['-C',mathlib,'diff','--quiet',commit,'--','Mathlib','Mathlib.lean']);
const inventory = read(path.join(root, 'verification/SOURCE-MANIFEST.json')).sha256;
// doc-gen4 also lists Init as the implicit import of each module.
const modules = new Set(['Init','Mathlib']);
const supported = mod => /^(?:Mathlib|Init|Lean|Std)(?:\.|$)/.test(mod);
for (const file of Object.keys(inventory)) {
  const project = file.startsWith('lean/');
  const rel = (project ? file.slice(5) : path.basename(file)).replace(/\.lean$/, '.ilean');
  const info = read(path.join(project ? objects : comparator, rel));
  for (const key of Object.keys(info.references)) {
    const id = JSON.parse(key).c;
    if (id && supported(id.m)) modules.add(id.m);
  }
  for (const [mod] of info.directImports) if (supported(mod)) modules.add(mod);
}
const index = {};
for (const mod of [...modules].sort()) {
  const lib = mod === 'Mathlib' || mod.startsWith('Mathlib.');
  const dir = lib ? path.join(mathlib,'.lake/build/lib/lean') : path.join(sysroot,'lib/lean');
  const rel = mod.replaceAll('.','/');
  const file = path.join(dir, rel + '.ilean');
  const src = path.join(lib ? mathlib : path.join(sysroot,'src/lean'), rel + '.lean');
  if (!(fs.existsSync(src) && fs.existsSync(file))) continue;
  const info = read(file);
  if (info.module !== mod || info.version !== 5) throw Error('Unexpected upstream interface: ' + mod);
  const lines = fs.readFileSync(src,'utf8').split('\n');
  const names = new Map();
  function save(name, range) {
    if (!range || name.startsWith('_private.') || !lines[range[0]]?.trim()) return;
    names.set(name, range[0]+1);
  }
  for (const [name,range] of Object.entries(info.decls)) save(name, range.slice(4));
  for (const [key,v] of Object.entries(info.references)) {
    const id = JSON.parse(key).c;
    if (id?.m === mod) save(id.n, v.definition);
  }
  index[mod] = Object.fromEntries([...names].sort(([a],[b]) => a < b ? -1 : a > b ? 1 : 0));
}
const output = new URL('upstream-index.json.gz', import.meta.url);
fs.writeFileSync(output, gzipSync(JSON.stringify({lean:version,mathlib:commit,modules:index}),{level:9}));
console.log(Object.keys(index).length + ' pinned upstream modules');
