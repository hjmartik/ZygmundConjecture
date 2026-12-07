// Extract names and source locations from the Lean build used by the source browser.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [objects, output] = process.argv.slice(2);
if (!objects || !output || process.argv.length !== 4) {
  throw Error('Usage: node tools/site/proof-declarations.mjs ILEAN_ROOT OUTPUT.gz');
}
const digest = data => createHash('sha256').update(data).digest('hex');
const manifest = fs.readFileSync(path.join(root, 'verification/SOURCE-MANIFEST.json'));
const inventory = JSON.parse(manifest).sha256;
const specs = JSON.parse(fs.readFileSync(path.join(root,'verification/inputs/SNAPSHOT.json'))).specification_sources;
const files = Object.keys(inventory).filter(f => f.startsWith('lean/')).sort();
const rows = [];
for (const [index, file] of files.entries()) {
  const mod = file.slice(5,-5).replaceAll('/','.');
  const source = fs.readFileSync(path.join(root,file),'utf8');
  if (digest(source) !== inventory[file]) throw Error('Source differs from release: ' + file);
  const info = JSON.parse(fs.readFileSync(path.join(objects, file.slice(5,-5) + '.ilean')));
  if (info.version !== 5 || info.module !== mod) throw Error('Unexpected reference data: ' + file);
  const lines = source.split('\n');
  const starts = [];
  let offset = 0;
  for (const line of lines) {starts.push(offset); offset += line.length + 1;}
  const refs = new Map();
  for (const [key,value] of Object.entries(info.references)) {
    const c = JSON.parse(key).c;
    if (c?.m === mod && Object.hasOwn(specs,mod) && value.definition && !Object.hasOwn(info.decls,c.n)) {
      const [line,start,endLine,end] = value.definition;
      if (line === endLine && c.n.endsWith('.' + lines[line].slice(start,end))) {
        rows.push([c.n,index,line+1,'spec',null]);
      }
    }
    if (c && Object.hasOwn(specs, c.m)) {
      for (const [l,a,last,b,owner] of value.usages) {
        if (l !== last) continue;
        if (!refs.has(owner)) refs.set(owner,[]);
        refs.get(owner).push([starts[l] + a, starts[l] + b, c.n]);
      }
    }
  }
  for (const [name,range] of Object.entries(info.decls)) {
    const [, ,last, lastCol, line, start, endLine, end] = range;
    if (name.startsWith('_private.') || line !== endLine) continue;
    const token = lines[line].slice(start,end).replace(/^_root_\./,'');
    if (!token || !(name === token || name.endsWith('.'+token))) continue;
    const command = /\b(theorem|lemma|def|abbrev|structure|class|inductive)\s*$/.exec(lines[line].slice(0,start))?.[1];
    const isProof = command === 'theorem' || command === 'lemma';
    if (!isProof && !Object.hasOwn(specs, mod)) continue;
    // Only simple result types and single-name aliases inherit a statement link.
    // References in hypotheses or in a proof body say nothing about the theorem's type.
    const afterName = starts[line] + end;
    const endDecl = starts[last] + lastCol;
    const exact = (refs.get(name) ?? []).filter(([a,b]) => {
      if (a < afterName || b > endDecl) return false;
      const before = source.slice(afterName,a);
      const after = source.slice(b,endDecl);
      return isProof ? /^\s*:\s*$/.test(before) && /^\s*:=/.test(after)
        : ['abbrev','def'].includes(command) && /^\s*:\s*Prop\s*:=\s*$/.test(before) && !after.trim();
    });
    rows.push([name,index,line+1,isProof ? 'theorem' : 'spec', exact.length === 1 ? exact[0][2] : null]);
  }
}
const data = {version:1, manifest:digest(manifest), files, rows};
fs.writeFileSync(output,gzipSync(JSON.stringify(data),{level:9}));
console.log(rows.length + ' declaration locations');
