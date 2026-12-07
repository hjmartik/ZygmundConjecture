// SPDX-License-Identifier: Apache-2.0
// Build excerpts from the checked source, the doc-gen4 declaration bounds
// and the same Verso token and link tables as the full source browser.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';

const guides = ['main-statements','supporting-statements','martingale-estimates','counting-principle','continuous-estimates','definitions'];
export function buildStatementPreviews(out,index,ranges,{locations,apiData,verified}) {
  const directory = path.join(out,'statement-previews');
  fs.mkdirSync(directory,{recursive:true});
  const catalog = new Map();
  const documents = new Map();
  const upstreamTips = JSON.parse(fs.readFileSync(path.join(out,'api-tips.json'),'utf8'));
  const addressed = new Map();
  const definitions = new Map();
  const pending = new Map();
  for (const loc of locations.values()) {
    if (loc.kind==='spec') catalog.set(loc.file+':'+loc.line,loc);
  }

  function getDocument(file) {
    if (documents.has(file)) return documents.get(file);
    const source = fs.readFileSync(path.join(out,'..',file),'utf8');
    const entry = index.entries[index.files.indexOf(file)];
    if (!entry || createHash('sha256').update(source).digest('hex')!==entry.sha256)
      throw Error('Source does not match reading data: '+file);
    const lines = source.split('\n');
    let offset=0;
    const starts=lines.map(line=>{const start=offset;offset+=line.length+1;return start;});
    const tips=new Map(entry.semantic.filter(([,kind])=>kind==='tips').map(([chunk])=>
      [chunk,JSON.parse(fs.readFileSync(path.join(out,'source',file+'.html.'+chunk+'.tips.json')))]));
    const doc={source,lines,starts,entry,tips};
    documents.set(file,doc);
    return doc;
  }

  function excerpt(file,line) {
    const {source,lines,starts,entry,tips} = getDocument(file);
    const matches=[];
    for (const [first,ends] of ranges.get(file) ?? []) {
      for (const end of ends) if (first<=line && end>=line) matches.push([first,end]);
    }
    if (matches.length!==1) throw Error('Ambiguous declaration range: '+file+':'+line);
    const [first,last]=matches[0];
    let end=last, owner='';
    const loc=catalog.get(file+':'+line);
    if (!loc) throw Error('Missing specification declaration: '+file+':'+line);
    const field=/^( +)[\p{L}_][\p{L}\p{M}\p{N}_']*\s*:/u.exec(lines[line-1]);
    if (field) {
      // A field link falls inside the structure range. The next sibling or
      // its docstring starts at the same indentation as the selected field.
      const structure=lines.slice(first-1,line-1).join('\n').match(/^structure\s+(\S+)/m);
      if (!structure || loc.name.split('.').at(-2)!==structure[1]) throw Error('Expected a specification field: '+file+':'+line);
      owner=structure[1];
      for (let i=line;i<last;i++) {
        if (lines[i].trim() && lines[i].search(/\S/)<=field[1].length) { end=i;break; }
      }
    }
    const lo=starts[line-1], hi=starts[end-1]+lines[end-1].length;
    const colors=entry.colors.filter(([a,b])=>a<hi && lo<b);
    const links=entry.links.filter(([a,b])=>a<hi && lo<b);
    const boundaries=new Set([lo,hi]);
    for (const [a,b] of [...colors,...links]) {boundaries.add(Math.max(a,lo));boundaries.add(Math.min(b,hi));}
    const points=[...boundaries].sort((a,b)=>a-b);
    const records=[],tipIds=new Map(),runs=[];
    let ci=0,li=0;
    for (let i=0;i+1<points.length;i++) {
      const start=points[i];
      while (colors[ci] && colors[ci][1]<=start) ci++;
      while (links[li] && links[li][1]<=start) li++;
      const c=colors[ci]?.[0]<=start?colors[ci]:null;
      const target=links[li]?.[0]<=start?links[li][2]:null;
      let href='',upstream='',tip;
      if (target!==null) {
        if (target<0) [href,upstream]=index.upstream[-1-target];
        else {
          const [fi,ln]=index.targets[target];
          const file=index.files[fi];
          href='source/'+file+'.html#L'+ln;
          const definition=catalog.get(file+':'+ln);
          if (definition && ['def','structure','class','inductive'].includes(apiData[definition.name]?.kind))
            pending.set(href,definition);
        }
      }
      if (c?.[3]!==undefined) {
        const [chunk,id]=c[3].split('.').map(Number);
        tip=tips.get(chunk)[id];
      } else if (upstream) tip=upstreamTips[upstream] ?? [upstream,''];
      let id=null;
      if (tip) {
        if (!tipIds.has(tip)) {tipIds.set(tip,records.length); records.push(tip);}
        id=tipIds.get(tip);
      }
      runs.push([source.slice(start,points[i+1]),c?.[2] ?? '',href,id,upstream]);
    }
    const reference = apiData[loc.name]?.docLink;
    if (!reference) throw Error('Missing reference entry for '+loc.name);
    const check = verified.get(loc.name);
    return {file,line,end,owner,...(check ? {check} : {}),name:loc.name.split('.').at(-1),reference:'api/'+reference.replace(/^\.\//,''),runs,tips:records};
  }

  function preview(file,line) {
    const key=file+':'+line;
    if (addressed.has(key)) return addressed.get(key);
    const parts=[excerpt(file,line)];
    // Expose the actual quantified proposition behind a direct Prop alias.
    // The compiler-derived table certifies the identity of its right-hand side.
    let loc=catalog.get(key);
    const seen=new Set();
    while (loc?.exact && locations.get(loc.exact)?.kind==='spec') {
      if (seen.has(loc.name)) throw Error('Cyclic statement alias: '+loc.name);
      seen.add(loc.name);
      loc=locations.get(loc.exact);
      parts.push(excerpt(loc.file,loc.line));
    }
    const data=JSON.stringify(parts);
    const name=createHash('sha256').update(data).digest('hex').slice(0,20)+'.json';
    fs.writeFileSync(path.join(directory,name),data);
    addressed.set(key,name);
    return name;
  }

  for (const guide of guides) {
    const file=path.join(out,guide+'.html');
    const role=guide==='definitions'?' data-definition-preview':'';
    const html=fs.readFileSync(file,'utf8').replace(/<a href="source\/(lean\/Zygmund\/(?:Specification|Statements|Definitions)\/[^"#]+\.lean)\.html#L(\d+)">/g,
      (tag,module,line)=>tag.slice(0,-1)+' data-statement-preview="statement-previews/'+preview(module,+line)+'"'+role+'>');
    fs.writeFileSync(file,html.replace('</head>',
      '<link rel="stylesheet" href="statement-preview.css"><script defer src="reader-doc.js"></script><script defer src="statement-preview.js"></script></head>'));
  }
  // Taking an excerpt can discover further definitions. A separate URL map
  // keeps mutually referring declarations out of each other's content hashes.
  for (const [href,loc] of pending) definitions.set(href,'statement-previews/'+preview(loc.file,loc.line));
  fs.writeFileSync(path.join(out,'definition-index.json'),JSON.stringify(Object.fromEntries(definitions)));
  for (const ext of ['js','css']) fs.copyFileSync(new URL('./statement-preview.'+ext,import.meta.url),path.join(out,'statement-preview.'+ext));
  const current=new Set(addressed.values());
  for (const name of fs.readdirSync(directory)) if (/^[0-9a-f]{20}\.json$/.test(name) && !current.has(name)) fs.unlinkSync(path.join(directory,name));
}
