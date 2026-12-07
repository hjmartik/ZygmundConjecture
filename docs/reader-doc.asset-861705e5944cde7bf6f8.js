// SPDX-License-Identifier: Apache-2.0
// Resolved names refer to the same pinned source pages throughout the site.
(() => {
  const root=new URL('.',document.currentScript.src);
  let symbols, loading;
  const displayName=name=>name.replace(/^_private\.(?:[^.]+\.)*?\d+\./u,'');
  window.leanCardNamesReady=()=>!!symbols;
  window.loadLeanCardNames=function () {
    return loading ??= fetch(new URL('card-symbols.asset-6cffb5d9a2bdffeefd83.json',root)).then(r=>{
      if (!r.ok) throw Error('Unavailable source locations');
      return r.json();
    }).then(rows=>{symbols=rows;}).catch(()=>{loading=null;});
  };
  const keywords = new Set(('∀ ∃ ∃! λ ∀ᵐ ∃ᵐ ∀ᶠ fun forall let in have show from by match with if then else '+
    'do return Type Sort Prop theorem def abbrev instance where').split(' '));
  const tokens = /\/-|--[^\n]*|"(?:\\[\s\S]|[^"\\])*"|'(?:\\(?:u\{[\da-fA-F]+\}|u[\da-fA-F]{4}|x[\da-fA-F]{2}|.)|[^'\\\n])'|«[^»]*»|[\p{L}_][\p{L}\p{M}\p{N}_'!?₊₋₌₍₎]*|0[xX][\da-fA-F_]+|0[bB][01_]+|\d[\d_]*(?:\.\d[\d_]*)?|∀[ᵐᶠ]?|∃[!ᵐ]?|[λ⊢→↔⇒]|=>|:=/gu;
  function lexical(node,text) {
    const scan = new RegExp(tokens);
    let end = 0, match;
    while ((match = scan.exec(text))) {
      let token = match[0], kind;
      if (token === '/-') {
        const delimiters = /\/-|-\//g;
        delimiters.lastIndex = scan.lastIndex;
        let depth = 1, next;
        while (depth && (next = delimiters.exec(text))) depth += next[0] === '/-' ? 1 : -1;
        scan.lastIndex = depth ? text.length : delimiters.lastIndex;
        token = text.slice(match.index,scan.lastIndex);
        kind = 'comment';
      } else if (token.startsWith('--')) kind = 'comment';
      else if (token === '⊢') kind = 'goal';
      else if (keywords.has(token)) kind = 'kw';
      else if (/^["'0-9]/u.test(token)) kind = 'lit';
      else {continue;}
      if (match.index > end) node.append(text.slice(end,match.index));
      const span = document.createElement('span');
      span.className = 'lean-'+kind;
      span.textContent = token;
      node.append(span);
      end = scan.lastIndex;
    }
    if (end < text.length) node.append(text.slice(end));
  }
  window.leanExpression=function (text,tag='pre',marks=[]) {
    const node=document.createElement(tag);
    node.className='lean-expression';
    let end=0;
    for (const [at,len,id,declaration] of marks) {
      lexical(node,text.slice(end,at));
      const word=text.slice(at,at+len);
      if (id===-3) {
        const split=word.lastIndexOf('.')+1;
        const prefix=document.createElement('span');
        prefix.className='lean-namespace';prefix.textContent=word.slice(0,split);
        if (split) prefix.append(document.createElement('wbr'));
        const head=document.createElement('strong');
        head.className='lean-card-name';head.textContent=word.slice(split);
        const [name,href]=symbols?.[declaration] ?? [];
        if (href) {
          const link=document.createElement('a');link.className='lean-card-heading';
          link.href=new URL(href,root).href;link.title=displayName(name);link.append(prefix,head);
          node.append(link);
        } else node.append(prefix,head);
      } else {
        const [name,href]=symbols?.[id] ?? [];
        const token=document.createElement(href?'a':id===-2?'strong':'span');
        token.className=id<0?'lean-local':'lean-constant';
        token.textContent=word;
        if (name) token.title=displayName(name);
        if (href) token.href=new URL(href,root).href;
        node.append(token);
      }
      end=at+len;
    }
    lexical(node,text.slice(end));
    return node;
  };
})();
// Render common inline notation in declaration cards. Keep Lean code and all
// other docstring text literal, including angle brackets in inequalities.
window.leanDeclarationContents = function (signature, doc, marks) {
  const pre = window.leanExpression(signature,'pre',marks);
  if (!doc) return [pre];
  const paragraph = document.createElement('p');
  paragraph.className = 'lean-doc';
  const inline = /`([^`\n]+)`|\bL\^([a-zA-Z0-9]+)\b/gu;
  let end = 0;
  for (const match of doc.matchAll(inline)) {
    paragraph.append(doc.slice(end,match.index));
    if (match[1] !== undefined) {
      const code = document.createElement('code');
      code.textContent = match[1];
      paragraph.append(code);
    } else {
      const power = document.createElement('sup');
      power.textContent = match[2];
      paragraph.append('L',power);
    }
    end = match.index + match[0].length;
  }
  paragraph.append(doc.slice(end));
  return [paragraph,pre];
};
