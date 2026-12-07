// SPDX-License-Identifier: Apache-2.0
// Bind SubVerso's semantic annotations to the exact strings in the source reader.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {gzipSync,gunzipSync} from 'node:zlib';
import {addUpstreamLocations} from './card-upstream.mjs';
import {externalDeclaration} from './upstream.mjs';

const root=fileURLToPath(new URL('../../',import.meta.url));
const [objects,comparator,literate,output,mathlib,sysroot]=process.argv.slice(2);
if (!output) throw Error('Usage: collect-card-data.mjs PROJECT_ILEANS COMPARATOR_ILEANS VERSO_JSON OUTPUT.gz [MATHLIB LEAN_SYSROOT]');
const packed=file=>JSON.parse(gunzipSync(fs.readFileSync(file)));
const input=new URL('source-index.json.gz',import.meta.url);
const index=packed(input);
const apiInput=new URL('api-tips.json.gz',import.meta.url);
const api=packed(apiInput);
const targetMap=new Map();
const symbols=[], symbolIds=new Map();
const annotations=[[]], annotationIds=new Map([['[]',0]]);
const local=-1, binder=-2, header=-3;

// Both comparator namespaces can declare an identically named constant.
// Use the current module when it owns the name; leave ambiguous targets unlinked.
const modules=index.files.map(file=>(file.startsWith('lean/')?file.slice(5,-5):path.basename(file,'.lean')).replaceAll('/','.'));
for (const [i,file] of index.files.entries()) {
  const module=modules[i];
  const hash=createHash('sha256').update(fs.readFileSync(path.join(root,file))).digest('hex');
  if (hash!==index.entries[i].sha256) throw Error('Source differs from the reading index: '+file);
  const info=JSON.parse(fs.readFileSync(path.join(file.startsWith('lean/')?objects:comparator,module.replaceAll('.','/')+'.ilean')));
  if (info.module!==module) throw Error('Mismatched interface: '+file);
  function register(name,line) {
    if (!targetMap.has(name)) targetMap.set(name,new Map());
    targetMap.get(name).set(module,'source/'+file+'.html#L'+(line+1));
  }
  for (const [name,range] of Object.entries(info.decls)) register(name,range[4]);
  for (const [key,ref] of Object.entries(info.references)) {
    const id=JSON.parse(key).c;
    if (id?.m===module && ref.definition) register(id.n,ref.definition[0]);
  }
}
function symbol(name,module) {
  // Verso elaborates the current file with an anonymous main module.
  // Restore its module component only upon a matching private definition.
  if (/^_private\.\d+\./u.test(name)) {
    const exact='_private.'+module+'.'+name.slice('_private.'.length);
    if (targetMap.get(exact)?.has(module)) name=exact;
  }
  const defs=targetMap.get(name);
  const href=defs ? defs.get(module) ?? (defs.size===1 ? defs.values().next().value : '') : externalDeclaration(name);
  const key=JSON.stringify([name,href || '']);
  if (!symbolIds.has(key)) { symbolIds.set(key,symbols.length); symbols.push([name,href || '']); }
  return symbolIds.get(key);
}
function intern(marks) {
  const key=JSON.stringify(marks);
  if (!annotationIds.has(key)) {annotationIds.set(key,annotations.length);annotations.push(marks);}
  return annotationIds.get(key);
}
// The same printed string can occur with different local meanings. Keep only
// the spans on which every elaborated occurrence considered here agrees.
function common(a,b) {
  if (a===b) return a;
  const allowed=new Set(annotations[b].map(String));
  return intern(annotations[a].filter(m=>allowed.has(String(m))));
}
function remember(map,key,id) {
  map.set(key,map.has(key)?common(map.get(key),id):id);
}
// Delaboration can attach an entire application to its parentheses. Offer
// navigation on written names and named notation, keeping punctuation quiet.
function nameToken(s) {
  return /^[\p{L}_«][\p{L}\p{M}\p{N}_'.!?«»₊₋₌₍₎]*$/u.test(s) ||
    /^(?:ℝ≥0∞?|∑|∏|∫|∫⁻)$/u.test(s);
}
function kindOf(token,module) {
  const kind=token.kind;
  if ((kind?.const || kind?.anonCtor) && nameToken(token.content)) return symbol((kind.const ?? kind.anonCtor).name.join('.'),module);
  if (kind?.var || kind?.levelVar) return local;
}
// Format tags are positions in Lean's pretty-printer tree. Some exceed 2^53.
// Preserve large integer identifiers before parsing. Quoted Lean text and the
// annotation object's string keys pass through untouched, including escapes.
function signatureMarks(format,text,start,module) {
  if (!format) return [];
  const lossless=format.replace(/"(?:[^"\\]|\\.)*"|\b\d{16,}\b/g,
    token=>token.startsWith('"')?token:'"'+token+'"');
  const {fmt,annotations:tags}=JSON.parse(lossless);
  let at=start, valid=true;
  const marks=[];
  function visit(node,role) {
    if (typeof node==='string') {
      const pieces=node.matchAll(/\S+/gu);
      for (const [word] of pieces) {
        while (at<text.length && /\s/u.test(text[at])) at++;
        if (!text.startsWith(word,at)) {valid=false;return;}
        if (role!==undefined && (role<0 || nameToken(word))) marks.push([at,word.length,role]);
        at+=word.length;
      }
    } else if (Array.isArray(node)) {
      switch (node[0]) {
        case 2: break;
        case 3: visit(node[2],role); break;
        case 4: visit(node[1],role); visit(node[2],role); break;
        case 5: case 6: visit(node[1],role); break;
        case 7: {
          const tag=tags[node[1]], binding=tag?.binding ?? '';
          const r=binding.startsWith('const-')?symbol(binding.slice(6),module):
            (tag?.cssClass==='var' || tag?.cssClass==='level-var')?local:undefined;
          visit(node[2],r); break;
        }
        default: throw Error('Unknown SubVerso format node '+node[0]);
      }
    }
  }
  visit(fmt);
  return valid && !text.slice(at).trim() ? marks : [];
}

function cardCollector(module,raw) {
  const tipMap=new Map(), goalMap=new Map(), seen=new Set(), seenTokens=new Set();
  function tip(t) {
    const k=t.kind;
    if (!k || typeof k!=='object') return;
    const data=Object.values(k)[0];
    const type=data.signature || data.type || '', doc=data.docs || data['doc?'] || '';
    if (!type && !doc) return;
    const sig=data.signature || (type?t.content+' : '+type:t.content);
    const offset=data.signature ? 0 : t.content.length+3;
    const marks=signatureMarks(data.signatureFormat || data.typeFormat,sig,offset,module);
    const name=(k.const ?? k.anonCtor)?.name?.join('.');
    if (name && data.signature) {
      const head=/^[^\s({[:]+/u.exec(sig)?.[0]?.replace(/\.$/u,'');
      if (head && (name===head || name.endsWith('.'+head))) {
        while (marks.length && marks[0][0]<head.length) marks.shift();
        marks.unshift([0,head.length,header,symbol(name,module)]);
      }
    } else if (k.var && t.content) marks.unshift([0,t.content.length,binder]);
    const id=intern(marks);
    remember(tipMap,JSON.stringify([sig,doc]),id);
    if (name && api[name]?.[0]===sig && api[name][1]===doc) remember(apiMarks,name,id);
  }
  function source(key) {
    if (seen.has(key)) return;
    seen.add(key);
    const n=raw.code[key];
    if (n.token && !seenTokens.has(n.token.tok)) {
      seenTokens.add(n.token.tok);tip(raw.tokens[n.token.tok]);
    } else if (n.seq) n.seq.highlights.forEach(source);
    else if (n.span || n.tactics) source((n.span ?? n.tactics).content);
  }
  for (const item of raw.items) for (const part of item.code) if (part.highlighted!==undefined) source(part.highlighted);
  const memo=new Map();
  function parts(key) {
    if (memo.has(key)) return memo.get(key);
    const n=raw.code[key];
    let value;
    if (n.token) {
      const t=raw.tokens[n.token.tok]; value=[[t.content,kindOf(t,module)]];
    } else if (n.seq) value=n.seq.highlights.flatMap(parts);
    else if (n.text || n.unparsed) value=[[(n.text ?? n.unparsed).str]];
    else if (n.span || n.tactics) value=parts((n.span ?? n.tactics).content);
    else if (n.point) value=[];
    else throw Error('Unknown Verso expression fragment');
    memo.set(key,value);
    return value;
  }
  function expression(runs) {
    let text='';const marks=[];
    for (const [s,r] of runs) {
      if (s && r!==undefined) marks.push([text.length,s.length,r]);
      text+=s;
    }
    remember(goalMap,text,intern(marks));
  }
  for (const g of Object.values(raw.goals)) {
    expression([[g.goalPrefix ?? '⊢ '],...parts(g.conclusion)]);
    for (const h of g.hypotheses) {
      const names=h.names.flatMap((key,i)=>[...(i?[[' ']]:[]),[raw.tokens[key].content,binder]]);
      expression([...names,[' : '],...parts(h.typeAndVal)]);
    }
  }
  return {tipMap,goalMap};
}

const apiMarks=new Map(),files=[];
let typed=0, plain=0;
for (const [i,file] of index.files.entries()) {
  const stem=path.join(literate,modules[i]+'.json');
  const raw=fs.existsSync(stem)?JSON.parse(fs.readFileSync(stem)):packed(stem+'.gz');
  if (raw.module!==modules[i]) throw Error('Mismatched Verso module: '+file);
  const {tipMap,goalMap}=cardCollector(raw.module,raw.items);
  files.push(index.entries[i].semantic.map(([,kind,encoded])=>{
    const data=JSON.parse(gunzipSync(Buffer.from(encoded,'base64')));
    if (kind==='tips') return data.map(row=>{
      const id=tipMap.get(JSON.stringify(row)) ?? 0;
      if (id) typed++;else plain++;
      return id;
    });
    return data.strings.map(s=>{
      if (!goalMap.has(s)) throw Error('Unmatched proof-state text in '+file+': '+s);
      return goalMap.get(s);
    });
  }));
}
if (!typed || !annotations.some(row=>row.some(([, ,r])=>r===local))) throw Error('No semantic card annotations collected');
// Only ship identities and annotations reached by an actual displayed record.
const used=new Set([0,...apiMarks.values()]);
for (const chunks of files) for (const ids of chunks) for (const id of ids) used.add(id);
const compactIds=new Map(), compactSymbols=[], compactAnnotations=[], symbolMap=new Map();
function keepSymbol(id) {
  if (!symbolMap.has(id)) {symbolMap.set(id,compactSymbols.length);compactSymbols.push(symbols[id]);}
  return symbolMap.get(id);
}
for (const id of [...used].sort((a,b)=>a-b)) {
  compactIds.set(id,compactAnnotations.length);
  compactAnnotations.push(annotations[id].map(([start,len,role,target])=>{
    if (role===header) return [start,len,role,keepSymbol(target)];
    return [start,len,role<0?role:keepSymbol(role)];
  }));
}
for (const chunks of files) for (const ids of chunks) for (let i=0;i<ids.length;i++) ids[i]=compactIds.get(ids[i]);
if (mathlib && sysroot) addUpstreamLocations(compactSymbols,mathlib,sysroot,
  JSON.parse(fs.readFileSync(path.join(root,'verification/inputs/PIN.json'))));
const apiIds=Object.fromEntries([...apiMarks].map(([name,id])=>[name,compactIds.get(id)]));
const digest=createHash('sha256').update(fs.readFileSync(input)).digest('hex');
const apiDigest=createHash('sha256').update(fs.readFileSync(apiInput)).digest('hex');
fs.writeFileSync(output,gzipSync(JSON.stringify({digest,apiDigest,symbols:compactSymbols,annotations:compactAnnotations,api:apiIds,files}),{level:9}));
console.log('Annotated '+typed+' hover records; '+plain+' plain. '+compactSymbols.length+' declaration identities.');
