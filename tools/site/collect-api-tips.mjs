// Generate declaration signatures from Verso's elaborated specification tokens.
import fs from 'node:fs';
import path from 'node:path';
import {gzipSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';
const root=fileURLToPath(new URL('../../',import.meta.url));
const [literate] = process.argv.slice(2);
if (!literate) throw Error('Usage: node collect-api-tips.mjs VERSO_JSON_DIRECTORY');
const spec = JSON.parse(fs.readFileSync(path.join(root,'verification/inputs/SNAPSHOT.json'))).specification_sources;
const tips = new Map();
for (const mod of Object.keys(spec).sort()) {
  const doc = JSON.parse(fs.readFileSync(path.join(literate,mod+'.json')));
  if (doc.module !== mod) throw Error('Mismatched Verso document: '+mod);
  for (const token of Object.values(doc.items.tokens)) {
    const c = token.kind?.const;
    if (!c?.signature || !Array.isArray(c.name)) continue;
    const name = c.name.join('.');
    if (!tips.has(name) || c.isDef) tips.set(name,[c.signature,c.docs ?? '']);
  }
}
// Summation is printed as notation in the specification. Its macro supplies the
// canonical name; an explicit use in the proof library supplies the signature.
if (!tips.has('Finset.sum')) {
  const files = JSON.parse(fs.readFileSync(path.join(root,'verification/SOURCE-MANIFEST.json'))).sha256;
  for (const file of Object.keys(files).filter(f=>f.startsWith('lean/')).sort()) {
    if (!/\bFinset\.sum\b/.test(fs.readFileSync(path.join(root,file),'utf8'))) continue;
    const module = file.slice(5,-5).replaceAll('/','.');
    const doc = JSON.parse(fs.readFileSync(path.join(literate,module+'.json')));
    const term = Object.values(doc.items.tokens).map(t=>t.kind?.const).find(c=>c?.name?.join('.')==='Finset.sum' && c.signature);
    if (term) { tips.set('Finset.sum',[term.signature,term.docs ?? '']); break; }
  }
}
fs.writeFileSync(new URL('api-tips.json.gz',import.meta.url),gzipSync(JSON.stringify(Object.fromEntries(tips)),{level:9}));
