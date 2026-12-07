// SPDX-License-Identifier: Apache-2.0
(() => {
  const article=document.querySelector('.guide-content');
  if (!article) return;
  const el=(tag,cls,text)=>{
    const node=document.createElement(tag);
    if (cls) node.className=cls;
    if (text) node.textContent=text;
    return node;
  };
  const card=el('div','statement-name-card');
  card.id='statement-name-card';
  card.hidden=true;
  document.body.append(card);
  const info=new WeakMap();
  let active, timer;
  function dismiss() {
    clearTimeout(timer);
    active?.removeAttribute('aria-details');
    active?.removeAttribute('aria-describedby');
    active=null;
    card.hidden=true;
  }
  async function show(node) {
    dismiss();
    const {tip,upstream,expand}=info.get(node);
    active=node;
    if (!window.leanCardNamesReady()) await window.loadLeanCardNames();
    if (active!==node) return;
    card.replaceChildren(...window.leanDeclarationContents(...tip));
    const interactive=node.matches('a') || !!card.querySelector('a');
    card.setAttribute('role',interactive?'dialog':'tooltip');
    if (interactive) {
      card.setAttribute('aria-label','Lean type and documentation');
    } else card.removeAttribute('aria-label');
    if (expand) {
      const button=el('button','statement-toggle',node.getAttribute('aria-expanded')==='true'?'Hide definition':'Show definition');
      button.type='button';
      button.addEventListener('click',expand);
      card.append(button,' · ');
    }
    if (node.matches('a')) {
      const dest=el('a',null,upstream?'Pinned source':'Go to declaration');
      dest.href=node.href;
      card.append(dest);
      if (upstream) {
        const docs=el('a',null,'Current Mathlib documentation');
        docs.href='https://leanprover-community.github.io/mathlib4_docs/find/?pattern='+encodeURIComponent(upstream)+'#doc';
        card.append(' · ',docs);
      }
    }
    node.setAttribute(interactive?'aria-details':'aria-describedby',card.id);
    card.hidden=false;
    const r=node.getBoundingClientRect(), box=card.getBoundingClientRect();
    card.style.left=Math.max(8,Math.min(r.left,document.documentElement.clientWidth-box.width-8))+'px';
    card.style.top=(r.bottom+box.height+5<=innerHeight-8?r.bottom+5:Math.max(8,r.top-box.height-5))+'px';
  }
  const token=target=>target?.closest?.('[data-preview-tip]');
  article.addEventListener('pointerover',e=>{
    const node=token(e.target);
    if (!node || e.pointerType==='touch') return;
    clearTimeout(timer);
    if (active!==node) timer=setTimeout(()=>show(node),180);
  });
  function leave(e) {
    if (card.contains(e.relatedTarget) || (active && active.contains(e.relatedTarget))) return;
    clearTimeout(timer);
    timer=setTimeout(()=>{if (!card.contains(document.activeElement)) dismiss();},250);
  }
  article.addEventListener('pointerout',e=>{if(token(e.target)) leave(e);});
  card.addEventListener('pointerenter',()=>clearTimeout(timer));
  card.addEventListener('pointerleave',leave);
  article.addEventListener('focusin',e=>{if(token(e.target)) show(token(e.target));});
  document.addEventListener('focusin',e=>{if(active && !active.contains(e.target) && !card.contains(e.target)) dismiss();});
  document.addEventListener('pointerdown',e=>{if(!card.contains(e.target) && !token(e.target)) dismiss();});
  // Touch readers can inspect a linked name before following the card's source link.
  let touch=null;
  article.addEventListener('pointerdown',e=>{touch=e.pointerType==='touch'?token(e.target):null;});
  article.addEventListener('click',e=>{
    const node=token(e.target);
    if (e.defaultPrevented) {touch=null;return;}
    if (node && (node===touch || !node.matches('a'))) {e.preventDefault();show(node);}
    touch=null;
  });
  document.addEventListener('keydown',e=>{
    if (card.hidden) return;
    if (e.key==='Escape') {
      if (card.contains(document.activeElement)) active.focus({preventScroll:true});
      dismiss();e.preventDefault();
    } else if (e.key==='ArrowDown' && e.target===active && card.querySelector('a')) {
      e.preventDefault();card.querySelector('button,a').focus();
    }
  });
  window.addEventListener('resize',dismiss);
  document.addEventListener('scroll',e=>{if (!card.contains(e.target)) dismiss();},true);

  let serial=0;
  function display(part, aliasTarget, index, ancestors) {
    const box=el('div','statement-excerpt');
    if (part.owner) box.append(el('p','statement-caption','Field of '+part.owner));
    else if (aliasTarget) box.append(el('p','statement-caption','Definition of '+part.name));
    const pre=el('pre','source'), code=el('code');
    const nested=el('div','definition-body');
    nested.id='lean-definition-'+(++serial);
    nested.hidden=true;
    const source='source/'+part.file+'.html#L'+part.line;
    const path=new Set([...ancestors,source]);
    let current, hasDefinitions=false;
    let line=el('span','statement-line');
    code.append(line);
    function appendToken(text,color,href,id,upstream) {
      if (!href && !color && id===null) {line.append(text);return;}
      const node=el(href?'a':'span',[color?'lean-'+color:'',href?'lean-ref':''].filter(Boolean).join(' '),text);
      if (href) node.href=href;
      let expand;
      if (index[href] && !path.has(href)) {
        hasDefinitions=true;
        node.setAttribute('aria-controls',nested.id);
        node.setAttribute('aria-expanded','false');
        node.title='Show definition of '+text;
        const close=()=>{
          node.setAttribute('aria-expanded','false');
          nested.hidden=true;
          current=null;
        };
        expand=async()=>{
          dismiss();
          if (current?.node===node) {close();node.focus({preventScroll:true});return;}
          current?.close();
          const selection={node,close};
          current=selection;
          node.setAttribute('aria-expanded','true');
          nested.hidden=false;
          const back=el('button','definition-back','Back to '+text);
          back.type='button';
          back.onclick=()=>{close();node.focus();dismiss();};
          const heading=el('div','definition-heading');
          heading.append(el('strong',null,'Definition of '+text),back);
          const content=el('div');
          nested.replaceChildren(heading,content);
          back.focus({preventScroll:true});
          await fill(content,index[href],href,index,path,()=>current===selection);
          if (current===selection && document.activeElement===back && heading.getClientRects().length) {
            const rect=heading.getBoundingClientRect();
            const inset=parseFloat(getComputedStyle(heading).scrollMarginTop);
            // Leave the heading and the opening lines together in the viewport.
            if (rect.top<inset || rect.bottom+Math.min(96,innerHeight/4)>innerHeight)
              heading.scrollIntoView({block:'start',behavior:'instant'});
          }
        };
        node.addEventListener('click',e=>{
          if (node===touch || e.metaKey || e.ctrlKey || e.altKey || e.shiftKey) return;
          e.preventDefault();expand();
        });
      }
      if (id!==null) {
        node.dataset.previewTip='';
        info.set(node,{tip:part.tips[id],upstream,expand});
        if (!href) node.tabIndex=0;
      }
      line.append(node);
    }
    for (const [text,color,href,id,upstream] of part.runs) {
      for (const [i,piece] of text.split('\n').entries()) {
        if (i) {
          line.append('\n');
          line=el('span','statement-line');
          code.append(line);
        }
        if (piece) appendToken(piece,color,href,id,upstream);
      }
    }
    pre.append(code);box.append(pre);
    const link=el('a',null,'Open in source');
    link.href=source;
    const reference=el('a',null,'Specification reference');
    reference.href=part.reference;
    const actions=el('div','statement-actions');
    actions.append(link,' · ',reference);
    if (hasDefinitions && !ancestors.size)
      actions.append(el('span','definition-hint','Select a project definition in the code to read it here.'));
    box.append(actions);
    if (!ancestors.size && part.check) {
      const receipt = el('details','statement-check');
      receipt.append(el('summary',null,'Verification record'));
      const info = el('p');
      const guide = el('a',null,'Linux verification');
      guide.href = 'verifying.html';
      info.append('Comparator checked ',el('code',null,part.check.target),'. Axioms: ',
        part.check.axioms.join(', ') || 'none','. ',guide);
      receipt.append(info);
      box.append(receipt);
    }
    box.append(nested);
    return box;
  }

  const cache=new Map();
  function load(url) {
    if (!cache.has(url)) cache.set(url,fetch(url).then(response=>{
      if (!response.ok) throw Error('Statement unavailable');
      return response.json();
    }).catch(error=>{cache.delete(url);throw error;}));
    return cache.get(url);
  }
  async function fill(panel,url,source,index,path,isCurrent) {
    const status=el('span',null,'Loading Lean source…');
    status.setAttribute('role','status');
    panel.replaceChildren(status);
    try {
      const [parts,names]=await Promise.all([load(url),index ?? load('definition-index.asset-6e6fc72d3347a5c7f290.json').catch(()=>null)]);
      if (!isCurrent()) return false;
      panel.replaceChildren(...parts.map((part,i)=>display(part,i>0,names ?? {},path)));
      return names!==null;
    } catch {
      if (!isCurrent()) return false;
      const direct=el('a',null,'Open in source');
      direct.href=source;
      panel.replaceChildren('Could not load the preview. ',direct);
      return false;
    }
  }
  const rows=new Map();
  for (const [i,link] of [...article.querySelectorAll('a[data-statement-preview]')].entries()) {
    const row=link.closest('p');
    if (!row) continue;
    const inline=Array.from(row.childNodes).some(child=>child.nodeType===Node.TEXT_NODE && /[\p{L}\p{N}]/u.test(child.textContent));
    const definition=link.hasAttribute('data-definition-preview');
    const label=inline && !definition?'Lean statement':link.textContent;
    const toggle=el('button','statement-toggle',label);
    toggle.type='button';
    if (definition) toggle.setAttribute('aria-label','Definition of '+label);
    const panel=el('div','statement-panel');
    panel.id='statement-preview-'+(i+1);
    panel.hidden=true;
    toggle.setAttribute('aria-controls',panel.id);
    toggle.setAttribute('aria-expanded','false');
    const previous=rows.get(row) ?? row;
    previous.after(panel);rows.set(row,panel);
    if (inline && !definition) {
      const next=link.nextElementSibling;
      if (next) next.before(toggle,' · ');
      else row.append(' ',toggle);
    } else link.replaceWith(toggle);
    let ready=false, request=0;
    toggle.addEventListener('click',async()=>{
      const turn=++request;
      dismiss();
      panel.hidden=!panel.hidden;
      toggle.setAttribute('aria-expanded',String(!panel.hidden));
      if (panel.hidden || ready) return;
      const opened=await fill(panel,link.dataset.statementPreview,link.href,null,new Set(),()=>turn===request);
      if (turn===request) ready=opened;
    });
  }
})();
