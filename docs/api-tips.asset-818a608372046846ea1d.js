// Keep ordinary links usable while offering the elaborated type before following one.
(() => {
  const script = document.currentScript;
  const root = document.querySelector('main') ?? document.body;
  let target, timer, pending;
  const popup = document.createElement('div');
  popup.className = 'api-name-tip';
  popup.id = 'api-name-tip';
  popup.setAttribute('role','tooltip');
  popup.hidden = true;
  root.append(popup);
  function hide() {
    clearTimeout(timer);
    if (target?.getAttribute('aria-describedby') === popup.id) target.removeAttribute('aria-describedby');
    if (target?.getAttribute('aria-details')===popup.id) target.removeAttribute('aria-details');
    target = null;
    popup.hidden = true;
  }
  function nameFor(a) {
    if (!a?.closest('.decl') || !a.matches('a[href]')) return;
    if (a.dataset.upstreamName) return a.dataset.upstreamName;
    if (a.host !== location.host || !a.hash.startsWith('#Zygmund.')) return;
    return decodeURIComponent(a.hash.slice(1));
  }
  function show(a,delay) {
    if (target === a) return;
    hide();
    const name = nameFor(a);
    if (!name) return;
    target = a;
    timer = setTimeout(async () => {
      try {
        pending ??= fetch(new URL('api-tips.asset-6448ae4fa9e0b726ba4b.json',script.src)).then(r => {
          if (!r.ok) throw Error('Unavailable tips');
          return r.json();
        }).catch(err => { pending = null; throw err; });
        const [tips] = await Promise.all([pending,window.loadLeanCardNames()]);
        if (a !== target || (!Object.hasOwn(tips,name) && !a.dataset.upstreamSource)) return;
        const row = tips[name] ?? [name,''];
        popup.replaceChildren(...window.leanDeclarationContents(...row));
        if (a.dataset.upstreamSource) {
          const pin = document.createElement('a');
          pin.href = a.dataset.upstreamSource;
          pin.textContent = 'Pinned source';
          const docs = document.createElement('a');
          docs.href = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=' + encodeURIComponent(name) + '#doc';
          docs.textContent = 'Current Mathlib documentation';
          popup.append(pin, ' · ', docs);
        }
        popup.hidden = false;
        const interactive=!!popup.querySelector('a');
        popup.setAttribute('role',interactive?'dialog':'tooltip');
        if (interactive) popup.setAttribute('aria-label','Lean type and documentation');
        a.setAttribute(interactive?'aria-details':'aria-describedby',popup.id);
        const r=a.getBoundingClientRect(), s=popup.getBoundingClientRect();
        popup.style.left = Math.max(8,Math.min(r.left,document.documentElement.clientWidth-s.width-8))+'px';
        popup.style.top = (r.bottom+s.height+6 < innerHeight ? r.bottom+4 : Math.max(8,r.top-s.height-4))+'px';
      } catch { if (target === a) hide(); }
    },delay);
  }
  root.addEventListener('pointerover',e=>{ const link=e.target.closest('a'); if(e.pointerType!=='touch' && link && !popup.contains(link)) show(link,220); });
  root.addEventListener('pointerout',e=>{
    if (target?.contains(e.target) && !target.contains(e.relatedTarget) && !popup.contains(e.relatedTarget)) { clearTimeout(timer); timer=setTimeout(hide,300); }
  });
  popup.addEventListener('pointerenter',()=>clearTimeout(timer));
  popup.addEventListener('pointerleave',hide);
  root.addEventListener('focusin',e=>{if(!popup.contains(e.target)) show(e.target.closest('a'),0);});
  root.addEventListener('focusout',e=>{if(!popup.contains(e.relatedTarget)) hide();});
  root.addEventListener('keydown',e=>{
    if(e.key==='ArrowDown' && !popup.hidden && e.target===target && popup.querySelector('a')){
      e.preventDefault(); popup.querySelector('a').focus();
    }
  });
  window.addEventListener('keydown',e=>{if(e.key==='Escape') {if(popup.contains(document.activeElement)) target?.focus(); hide();}});
  window.addEventListener('scroll',hide,{passive:true});
})();
