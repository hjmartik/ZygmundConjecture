// Use elaborated declaration names and source locations from the pinned interfaces.
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';

const index = JSON.parse(gunzipSync(fs.readFileSync(new URL('upstream-index.json.gz',import.meta.url))));
const modulesByName = new Map();
for (const [mod,names] of Object.entries(index.modules)) {
  for (const name of Object.keys(names)) {
    modulesByName.set(name, modulesByName.has(name) ? null : mod);
  }
}
export function upstreamTarget({m,n}) {
  if (!m || !Object.hasOwn(index.modules,m)) return;
  const line = n === undefined ? null : index.modules[m][n];
  if (n !== undefined && !Number.isInteger(line)) return;
  const base = m.split('.')[0] === 'Mathlib'
    ? 'https://github.com/leanprover-community/mathlib4/blob/' + index.mathlib + '/'
    : 'https://github.com/leanprover/lean4/blob/' + index.lean + '/src/';
  return base + m.replaceAll('.','/') + '.lean' + (line ? '#L' + line : '');
}
export function externalDeclaration(name) {
  return upstreamTarget({m:modulesByName.get(name), n:name});
}
