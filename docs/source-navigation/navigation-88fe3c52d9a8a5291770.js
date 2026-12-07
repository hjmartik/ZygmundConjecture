// SPDX-License-Identifier: Apache-2.0
(() => {
  const host = document.querySelector('.source-navigation');
  if (!host) return;
  const dialog = host.querySelector('dialog');
  const open = host.querySelector('.source-open');
  const title = dialog.querySelector('h2');
  const query = dialog.querySelector('input');
  const status = dialog.querySelector('.source-status');
  const list = dialog.querySelector('ul');
  const more = dialog.querySelector('.source-more');
  const here = host.dataset.location;
  const catalogURL = new URL(host.dataset.catalog, document.baseURI);
  const sourceRoot = new URL('../source/', catalogURL);
  const pages = new Map();
  const moduleName = file => file.replace(/^(?:lean\/|verification\/comparator\/)/,'').replace(/\.lean$/,'').replaceAll('/','.');
  const folder = file => file.slice(0,file.lastIndexOf('/'));
  let pending, catalog, entries, results = [], shown, generation = 0, searching;
  async function json(url) {
    const response = await fetch(url);
    if (!response.ok) throw Error('Unavailable source index');
    return response.json();
  }
  const readingURL = new URL(host.dataset.reading, document.baseURI);
  const siteRoot = new URL('../', catalogURL);
  let readingRequest;
  async function readingLinks(ids, guidesOnly = false) {
    if (!ids.length) return [];
    readingRequest ??= json(readingURL).catch(() => { readingRequest = null; return {}; });
    const records = await readingRequest;
    const targets = new Map();
    for (const id of ids) {
      const record = records[id];
      if (record?.reference && !guidesOnly) targets.set(record.reference,['Specification reference','']);
      for (const [heading,href] of record?.guides ?? []) targets.set(href,['Read in guide',heading]);
    }
    const multiple = [...targets.values()].filter(([,heading])=>heading).length > 1;
    return [...targets].map(([href,[label,heading]]) => {
      const a = document.createElement('a');
      a.href = new URL(href,siteRoot);
      a.textContent = heading && multiple ? label+' · '+heading : label;
      if (heading) { a.title = heading; a.setAttribute('aria-label',label+' · '+heading); }
      return a;
    });
  }
  window.sourceReadingLinks = readingLinks;
  async function ready() {
    pending ??= json(catalogURL).catch(error => {pending = null; throw error;});
    catalog = await pending;
    if (entries) return;
    entries = [];
    function add(name,file,line,kind,scope,id) {
      const module = moduleName(file);
      const short = name.split('.').at(-1);
      const comparator = file.startsWith('verification/comparator/');
      const target = comparator && name.startsWith('ZygmundChecked.') &&
        (module === 'Challenge' || module === 'Solution');
      const label = target ? 'comparator target (' + module.toLowerCase() + ')' :
        (comparator ? 'comparator ' : '') + scope + kind;
      entries.push({id,name,file,line,kind,label,module,short,comparator,lower:short.toLowerCase(),
        path:module.toLowerCase(),full:name.toLowerCase(),filePath:file.toLowerCase()});
    }
    for (const [id,[name,i,line,kind,priv]] of catalog.names.entries()) add(name,catalog.files[i],line,kind,priv?'private ':'',id);
    for (const file of catalog.files) add(moduleName(file),file,0,'file','');
  }
  function proximity(file) {
    if (file === here) return 0;
    if (folder(file) === (here.endsWith('.lean') ? folder(here) : here)) return 1;
    return 2;
  }
  function subsequence(text,part) {
    let i = 0;
    for (const c of text) if (c === part[i] && ++i === part.length) return true;
    return false;
  }
  function rank(e,term,parts,fileQuery) {
    if (fileQuery) {
      const path = e.filePath.slice(0,-5);
      if (path === term || path.endsWith('/'+term)) return 0;
      if (path.includes(term)) return 2;
      if (parts.every(p=>path.includes(p))) return 3;
      return parts.every(p=>path.split('/').some(c=>subsequence(c,p))) ? 4 : 5;
    }
    if (e.lower === term || e.full === term || e.filePath === term) return 0;
    if (e.lower.startsWith(term)) return 1;
    if (e.lower.includes(term) || e.full.includes(term)) return 2;
    const components = e.path.split('.');
    if (parts.every(p=>e.full.includes(p)||e.filePath.includes(p))) return 3;
    if (parts.every(p=>components.some(c=>subsequence(c,p)) || subsequence(e.lower,p))) return 4;
    return 5;
  }
  function search() {
    if (!searching || !entries) return;
    const input = query.value.trim().toLowerCase();
    const fileQuery = input.includes('/') || input.endsWith('.lean');
    const term = fileQuery ? input.replace(/^\.\//,'').replace(/\.lean$/,'') : input;
    const parts = term.split(/[\s./]+/).filter(Boolean);
    const literal = [], abbreviated = [];
    if (input === '.lean') {
      for (const e of entries) if (e.kind === 'file') literal.push({e,score:0});
    } else if (parts.length) {
      for (const e of entries) {
        const score = rank(e,term,parts,fileQuery);
        if (score < 4) literal.push({e,score});
        else if (score === 4) abbreviated.push({e,score});
      }
    }
    const matches = literal.length ? literal : abbreviated;
    const exactFile = hit => fileQuery && hit.e.kind === 'file' && hit.score === 0;
    matches.sort((a,b) => {
      const fileFirst = Number(b.e.kind==='file') - Number(a.e.kind==='file');
      return Number(exactFile(b)) - Number(exactFile(a)) ||
        (fileQuery ? fileFirst : 0) || Number(a.e.comparator) - Number(b.e.comparator) ||
        a.score-b.score || proximity(a.e.file)-proximity(b.e.file) || fileFirst ||
        a.e.name.localeCompare(b.e.name) || a.e.file.localeCompare(b.e.file);
    });
    results = matches.map(m=>m.e);
    reset();
    status.textContent = !input ? '' : results.length ?
      results.length + (results.length===1 ? ' match' : ' matches') : 'No matching declarations or files.';
    append();
  }
  const groupLists = new Map();
  const groupSizes = new Map();
  function referenceList(r) {
    if (groupLists.has(r.file)) return groupLists.get(r.file);
    const item = document.createElement('li');
    const heading = document.createElement('h3');
    const lines = document.createElement('ul');
    const count = groupSizes.get(r.file);
    heading.textContent = r.module+' · '+count+(count===1?' line':' lines');
    item.className = 'reference-file';
    item.append(heading,lines);
    list.append(item);
    groupLists.set(r.file,lines);
    return lines;
  }
  function reset() { groupLists.clear(); groupSizes.clear(); shown=0; list.replaceChildren(); more.hidden=true; }
  function append() {
    const end = Math.min(shown+40,results.length);
    while (shown<end) {
      const r = results[shown++];
      const li = document.createElement('li'), a = document.createElement('a');
      const meta = document.createElement('small');
      a.href = new URL(r.file+'.html'+(r.line?'#L'+r.line:''),sourceRoot);
      a.textContent = searching ? (r.kind==='file' ? r.file.split('/').at(-1) : r.short) : 'Line '+r.line;
      meta.textContent = searching ? (r.kind==='file' ? r.label+' · '+r.file :
        r.label+' · in module '+r.module+' · line '+r.line) : r.snippet;
      if (searching && r.name!==r.short) a.title=r.name;
      if (!searching && r.open) {
        const badge = document.createElement('span');
        badge.className = 'reference-open';
        badge.textContent = 'open';
        badge.title = 'Brings this name into scope';
        a.append(' ',badge);
      }
      a.append(meta);
      li.append(a);
      const ids = searching ? (r.id === undefined ? [] : [r.id]) : r.owners ?? [];
      readingLinks(ids,!searching).then(links => {
        if (!links.length || !li.isConnected) return;
        const nav = document.createElement('div');
        nav.className = 'source-reading-links';
        nav.append(...links);
        li.append(nav);
      });
      (searching ? list : referenceList(r)).append(li);
    }
    more.hidden=shown>=results.length;
  }
  async function show(id) {
    const ticket=++generation;
    searching=id===undefined;
    reset();results=[];query.value='';query.parentElement.hidden=!searching;
    title.textContent=searching?'Go to name or file':'Recorded source references';
    status.textContent='Loading…';
    if (!dialog.open) dialog.showModal();
    (searching?query:dialog.querySelector('.source-close')).focus();
    try {
      await ready();
      if (ticket!==generation || !dialog.open) return;
      if (searching) {search();return;}
      const [name,f]=catalog.names[id];
      const shard=catalog.shards[Math.floor(id/catalog.pageSize)];
      if (!pages.has(shard)) pages.set(shard,json(new URL(shard,catalogURL)).catch(error=>{
        pages.delete(shard);
        throw error;
      }));
      const group=await pages.get(shard);
      if (ticket!==generation || !dialog.open) return;
      results=group[id%catalog.pageSize].map(([i,line,snippet,command,owners])=>{
        const file = catalog.files[i];
        return {file,module:moduleName(file),line,snippet,owners,open:command==='open'};
      });
      results.sort((a,b)=>Number(b.file===here)-Number(a.file===here) ||
        a.file.localeCompare(b.file,'en') || a.line-b.line);
      for (const r of results) groupSizes.set(r.file,(groupSizes.get(r.file) ?? 0)+1);
      title.textContent='References to '+name.split('.').at(-1);
      status.textContent=moduleName(catalog.files[f])+' · '+results.length+' source '+(results.length===1?'line':'lines')+'. Explicit names recorded by Lean. Implicit uses by tactics and instance search are omitted.';
      append();
    } catch {
      if (ticket===generation && dialog.open) status.textContent='Could not load the source index. Close and reopen to retry.';
    }
  }
  open.hidden=false;
  open.addEventListener('click',()=>show());
  document.addEventListener('click',event=>{
    const button=event.target.closest('[data-find-references]');
    if (button) show(Number(button.dataset.findReferences));
  });
  dialog.querySelector('.source-close').addEventListener('click',()=>dialog.close());
  more.addEventListener('click',append);
  query.addEventListener('input',search);
  dialog.addEventListener('click',event=>{if (event.target.closest('li a')) dialog.close();});
  dialog.addEventListener('close',()=>{if (!dialog.open) generation++;});
  dialog.addEventListener('keydown',event=>{
    const links=[...list.querySelectorAll('a')];
    const current=links.indexOf(document.activeElement);
    if (event.key==='ArrowDown' && links.length) {event.preventDefault();links[Math.min(current+1,links.length-1)].focus();}
    if (event.key==='ArrowUp' && current>=0) {event.preventDefault();(links[current-1]||(searching?query:dialog.querySelector('.source-close'))).focus();}
    if (event.key==='Enter' && event.target===query && links.length) {event.preventDefault();links[0].click();}
    if (event.key==='Escape') {event.stopPropagation();event.preventDefault();dialog.close();}
  });
  document.addEventListener('keydown',event=>{
    if (dialog.open || event.defaultPrevented || event.altKey || event.isComposing) return;
    const shortcut=(event.metaKey||event.ctrlKey) && event.key.toLowerCase()==='k';
    if (!shortcut && (event.key!=='/' || event.metaKey || event.ctrlKey || event.target.closest('input,textarea,select,[contenteditable=true]'))) return;
    event.preventDefault();show();
  });
})();
