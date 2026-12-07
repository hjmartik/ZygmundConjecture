// SPDX-License-Identifier: Apache-2.0
// A printed signature can mention classes absent from every source reference
// table. Consult their declarations in the pinned dependency interfaces.
import fs from 'node:fs';
import path from 'node:path';

export function addUpstreamLocations(symbols,mathlib,sysroot,pins) {
  const missing=new Map(symbols.filter(([name,url])=>!url && !/^(?:_private|Zygmund|ZygmundExamples|ZygmundChecked)(?:\.|$)/u.test(name)).map(row=>[row[0],row]));
  if (!missing.size) return;
  const escape=s=>s.replace(/[.*+?^$\x7b\x7d()|[\]\\]/g,'\\$&');
  const mentioned=new RegExp([...missing.keys()].map(escape).join('|'),'u');
  const found=new Map();
  function scan(dir,base,source,git) {
    for (const ent of fs.readdirSync(dir,{withFileTypes:true})) {
      const file=path.join(dir,ent.name);
      if (ent.isDirectory()) {scan(file,base,source,git);continue;}
      if (!ent.isFile() || !ent.name.endsWith('.ilean')) continue;
      const text=fs.readFileSync(file,'utf8');
      if (!mentioned.test(text)) continue;
      const rel=path.relative(base,file).slice(0,-6).split(path.sep).join('/');
      const owner=rel.replaceAll('/','.');
      if (!fs.existsSync(path.join(source,rel+'.lean'))) continue;
      const doc=JSON.parse(text);
      if (doc.module!==owner || doc.version!==5) throw Error('Unexpected pinned interface: '+file);
      const lines=new Map();
      for (const name of missing.keys()) if (Object.hasOwn(doc.decls,name)) lines.set(name,doc.decls[name][4]);
      for (const [key,ref] of Object.entries(doc.references)) {
        if (!ref.definition) continue;
        const id=JSON.parse(key).c;
        if (id?.m===owner && missing.has(id.n)) lines.set(id.n,ref.definition[0]);
      }
      for (const [name,line] of lines) {
        const href=git+rel+'.lean#L'+(line+1);
        found.set(name,found.has(name) && found.get(name)!==href?'':href);
      }
    }
  }
  const mathObjects=path.join(mathlib,'.lake/build/lib/lean');
  const coreObjects=path.join(sysroot,'lib/lean');
  scan(path.join(mathObjects,'Mathlib'),mathObjects,mathlib,'https://github.com/leanprover-community/mathlib4/blob/'+pins.mathlib_revision+'/');
  for (const dir of ['Init','Lean','Std']) scan(path.join(coreObjects,dir),coreObjects,path.join(sysroot,'src/lean'),'https://github.com/leanprover/lean4/blob/'+pins.lean_revision+'/src/');
  for (const [name,href] of found) missing.get(name)[1]=href;
}
