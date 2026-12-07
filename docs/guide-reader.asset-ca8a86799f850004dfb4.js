// Interactions for the mathematical guides. Section links work without scripting.
(() => {
  const layout = document.querySelector('.guide-layout');
  if (!layout) return;
  const header = document.querySelector('.reader-masthead');
  const root = document.documentElement;
  const rail = layout.querySelector('.guide-rail');
  const outline = rail.querySelector('.guide-outline');
  const links = [...rail.querySelectorAll('nav a')];
  const sections = links.map(a => document.getElementById(decodeURIComponent(a.hash.slice(1))));
  const wide = matchMedia('(min-width: 1120px)');
  function fitOutline() { if (outline) outline.open = wide.matches; }
  fitOutline(); wide.addEventListener('change',fitOutline);

  const nav = header.querySelector('.reader-nav');
  const menu = document.createElement('details');
  menu.className = 'guide-menu';
  const summary = document.createElement('summary');
  summary.textContent = 'Menu';
  menu.append(summary);
  const preference = header.querySelector('.reader-preference');
  const compact = matchMedia('(max-width: 1119px)');
  function fitMenu() {
    if (compact.matches && !menu.contains(nav)) { nav.replaceWith(menu); menu.append(nav); nav.append(preference); }
    if (!compact.matches && menu.isConnected) { menu.replaceWith(nav); nav.before(preference); menu.open = false; }
  }
  fitMenu(); compact.addEventListener('change',fitMenu);
  document.addEventListener('click',e => { if (!menu.contains(e.target)) menu.open = false; });
  menu.addEventListener('keydown',e => { if (e.key==='Escape') {menu.open=false;summary.focus();} });
  root.classList.add('interactive-guide');
  const resizeHeader = () => root.style.setProperty('--guide-bar',Math.ceil(header.getBoundingClientRect().height)+'px');
  resizeHeader(); new ResizeObserver(resizeHeader).observe(header);

  let tick = false, checkpoint = scrollY, current = -1;
  function follow() {
    tick = false;
    const y = Math.max(0,scrollY);
    if (y <= 24 || menu.open || header.matches(':has(:focus-visible)')) header.classList.remove('bar-away');
    else if (Math.abs(y-checkpoint)>8) header.classList.toggle('bar-away', y>checkpoint);
    if (Math.abs(y-checkpoint)>8 || y<=24) checkpoint=y;
    const top = header.offsetHeight+24;
    let section = -1;
    for (let i=0; i<sections.length && sections[i].getBoundingClientRect().top<=top; i++) section=i;
    if (y>0 && y+innerHeight >= document.documentElement.scrollHeight-2) section=sections.length-1;
    if (section!==current) {
      links[current]?.closest('.outline-section').classList.remove('current-section');
      links[current]?.removeAttribute('aria-current');
      links[section]?.closest('.outline-section').classList.add('current-section');
      links[section]?.setAttribute('aria-current','location');
      if (wide.matches && section>=0 && !rail.matches(':hover,:focus-within')) {
        const a=links[section], n=outline.querySelector('nav'), item=a.getBoundingClientRect(), box=n.getBoundingClientRect();
        if (item.bottom>box.bottom) n.scrollTop+=item.bottom-box.bottom;
        if (item.top<box.top) n.scrollTop+=item.top-box.top;
      }
      current=section;
    }
  }
  function later() { if (!tick) { tick=true; setTimeout(follow,24); } }
  addEventListener('scroll',later,{passive:true}); addEventListener('resize',later); addEventListener('hashchange',later);
  new ResizeObserver(later).observe(layout);
  header.addEventListener('focusin',() => header.classList.remove('bar-away'));
  rail.addEventListener('click',e => {if (!wide.matches && e.target.closest('nav a')) outline.open=false;});
  follow();

  // Preserve ordinary inline baselines. Only a formula wider than its entire
  // paragraph needs a scroll box of its own.
  function fitInlineMath() {
    for (const svg of layout.querySelectorAll('.math-inline mjx-container > svg')) {
      const span=svg.closest('.math-inline');
      const block=span.closest('p,li,td,th,h1,h2,h3,h4') ?? layout;
      span.classList.toggle('wide-inline',svg.getBoundingClientRect().width > block.clientWidth + 1);
    }
  }
  let lastWidth = 0;
  new ResizeObserver(entries => {
    const width=entries[0].contentRect.width;
    if (width!==lastWidth) {lastWidth=width;fitInlineMath();}
  }).observe(layout.querySelector('.guide-content'));
  window.MathJax?.startup?.promise?.then(fitInlineMath);

  const status = layout.querySelector('.guide-live');
  layout.addEventListener('click',async e => {
    const link = e.target.closest('.heading-link');
    if (!link || e.metaKey || e.ctrlKey || e.altKey || e.shiftKey) return;
    try { await navigator.clipboard.writeText(link.href); status.textContent='Link copied'; }
    catch {status.textContent='Link available in the address bar';}
    clearTimeout(status.timeout); status.timeout=setTimeout(() => status.textContent='',2200);
  });

  const dialog=layout.querySelector('.guide-search');
  const open=rail.querySelector('.guide-search-open');
  const input=dialog.querySelector('input'), list=dialog.querySelector('ul'), feedback=dialog.querySelector('.search-status');
  const fold = text => text.normalize('NFD').replace(/\p{M}/gu,'').toLowerCase().replace(/[^\p{L}\p{N}]+/gu,' ').trim();
  function highlightMatches(element, text, words) {
    let end = 0;
    for (const token of text.matchAll(/[\p{L}\p{N}][\p{L}\p{M}\p{N}]*/gu)) {
      const normalized = fold(token[0]);
      if (!words.some(word => normalized.includes(word))) continue;
      const emphasis = document.createElement('strong');
      emphasis.textContent = token[0];
      element.append(text.slice(end, token.index), emphasis);
      end = token.index + token[0].length;
    }
    element.append(text.slice(end));
  }
  function excerpt(passages, query, words) {
    let best, score=0;
    for (const passage of passages) {
      const text=fold(passage);
      const weight=(text.includes(query)?words.length+1:0)+words.filter(word=>text.includes(word)).length;
      if (weight>score) {best=passage;score=weight;}
    }
    // A heading-only hit can use a complete introductory sentence. Otherwise
    // the enclosing section is more helpful than an unrelated sentence fragment.
    best ??= passages.find(p=>!p.includes('…') && p.split(/\s+/).length>=6);
    if (!best) return '';
    const tokens=best.split(/\s+/);
    const first=tokens.findIndex(token=>words.some(word=>fold(token).includes(word)));
    const start=Math.max(0,Math.min(first-6,tokens.length-22));
    return (start?'… ':'')+tokens.slice(start,start+22).join(' ')+(start+22<tokens.length?' …':'');
  }
  let catalogue, loading;
  function search() {
    const query=fold(input.value);
    list.replaceChildren();
    if (!catalogue || !query) {feedback.textContent=catalogue ? '' : 'Loading guides…';return;}
    const words=query.split(' ');
    const matches=[];
    for(const row of catalogue) {
      if(!words.every(w => row.heading.includes(w) || row.body.includes(w))) continue;
      const score=(row.heading.includes(query)?6:0)+words.filter(w=>row.heading.includes(w)).length*2+(row.body.includes(query)?1:0);
      matches.push({row,score});
    }
    matches.sort((a,b)=>b.score-a.score);
    feedback.textContent = !matches.length ? 'No results' : matches.length>20 ? 'Showing the first 20 of '+matches.length+' results' : matches.length+' result'+(matches.length===1?'':'s');
    for (const {row} of matches.slice(0,20)) {
      const item=document.createElement('li'), link=document.createElement('a'), page=document.createElement('small');
      link.href=row.href;
      highlightMatches(link,row.title,words);
      page.textContent=[row.page,row.section].filter(Boolean).join(' › ');
      item.append(link); if (row.page!==row.title) item.append(page);
      const text=excerpt(row.passages,query,words);
      if (text) {
        const snippet=document.createElement('p');
        snippet.className='search-excerpt';
        highlightMatches(snippet,text,words);
        item.append(snippet);
      }
      list.append(item);
    }
  }
  open.hidden=false;
  open.addEventListener('click',async () => {
    dialog.showModal();input.focus();search();
    try {
      loading ??= fetch('guide-search.asset-079ab0f94fe1ca3f4142.json').then(r=>{if (!r.ok) throw Error(); return r.json();})
        .then(rows=>rows.map(row=>({...row,heading:fold(row.title),body:fold(row.text)})));
      catalogue=await loading;search();
    } catch { loading=null;feedback.textContent='Guide search could not load. Close and reopen to retry.'; }
  });
  dialog.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !e.isComposing) {
      e.preventDefault();
      dialog.close();
      open.focus();
    }
  });
  input.addEventListener('input',search);
  input.addEventListener('keydown',e => {
    const first=list.querySelector('a');
    if (first && e.key==='ArrowDown') {e.preventDefault();first.focus();}
    if (first && e.key==='Enter') {e.preventDefault();first.click();}
  });
  list.addEventListener('click',e=>{if (e.target.closest('a')) dialog.close();});
})();
