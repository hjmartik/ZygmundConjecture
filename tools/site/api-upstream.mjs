import {externalDeclaration,upstreamTarget} from './upstream.mjs';

const escape = s => s.replaceAll('&','&amp;').replaceAll('"','&quot;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const decode = s => s.replaceAll('&quot;','"').replaceAll('&#39;',"'").replaceAll('&lt;','<').replaceAll('&gt;','>').replaceAll('&amp;','&');

// doc-gen4 supplies canonical names in nested term spans. Only decorate the token
// that denotes the declaration. A tag can also cover a whole application.
export function linkApiUpstream(html) {
  const stack = [];
  let output = '';
  let last = 0;
  let anchorDepth = 0;
  function append(text) {
    if (stack.length) stack.at(-1).content += text;
    else output += text;
  }
  for (const match of html.matchAll(/<(?:span|a)\b[^>]*>|<\/(?:span|a)>/g)) {
    append(html.slice(last, match.index));
    const tag = match[0];
    if (tag === '</a>' || /^<a\b/.test(tag)) {
      anchorDepth += tag === '</a>' ? -1 : 1;
      append(tag);
    } else if (tag !== '</span>') {
      const name = tag.match(/ data-lean-name="([^"]*)"/)?.[1];
      stack.push({tag, name:name && decode(name), content:''});
    } else {
      const frame = stack.pop();
      if (!frame) throw Error('Unbalanced doc-gen4 span');
      let result = frame.tag + frame.content + tag;
      if (frame.name) {
        result = frame.content;
        const url = externalDeclaration(frame.name);
        if (url && anchorDepth === 0) {
          const reference = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=' + encodeURIComponent(frame.name) + '#doc';
          const open = '<a class="upstream-ref" data-upstream-name="' + escape(frame.name) +
            '" data-upstream-source="' + escape(url) + '" aria-label="' + escape(frame.name + ', current Mathlib documentation') +
            '" href="' + escape(reference) + '">';
          const text = decode(result.replace(/<[^>]*>/g,'')).trim();
          if (!/<a\b/.test(result) && (/^[\p{L}\p{N}_'.₀-₉ℝℤℕ∞]+$/u.test(text) || text === 'ℝ≥0∞')) {
            result = open + result + '</a>';
          } else if (frame.name === 'Finset.sum' && /^\s*(?:<span[^>]*>\s*)*∑/.test(result)) {
            result = result.replace('∑', open + '∑</a>');
          }
        }
      }
      append(result);
    }
    last = match.index + tag.length;
  }
  if (stack.length) throw Error('Unclosed doc-gen4 span');
  return (output + html.slice(last))
    .replace(/(<span class="fn">)([∀∃]|(?:fun|let|if|then|else|match|with)\b)/g, '$1<span class="api-keyword">$2</span>')
    .replace(/<span class="fn">(\d+)<\/span>/g,'<span class="fn api-numeral">$1</span>');
}

export function pinnedModuleLink(modulePath) {
  return upstreamTarget({m:modulePath.replace(/\.html$/, '').replaceAll('/','.')});
}
