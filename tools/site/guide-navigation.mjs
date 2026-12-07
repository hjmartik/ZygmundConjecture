// Build guide navigation from the same headings and fragment IDs as the published text.
const escape = s => s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const plain = html => html.replace(/<[^>]*>/g,' ').replace(/&(?:amp|lt|gt|quot|#39);/g,
  e => ({'&amp;':'&','&lt;':'<','&gt;':'>','&quot;':'"','&#39;':"'"}[e]))
  .replace(/\\[()[\]]/g,'').replace(/L\^p\b/g,'Lᵖ').replace(/\s+/g,' ').trim();

const main = [
  ['index.html','Overview'], ['main-statements.html','Main theorems'],
  ['supporting-statements.html','Supporting results'], ['definitions.html','Reading the Lean definitions'],
  ['verifying.html','Verification']
];
const branches = new Map([
  ['martingale-estimates.html',main[2]], ['counting-principle.html',main[2]], ['continuous-estimates.html',main[2]],
  ['linux-setup.html',main[4]], ['packaging-tests.html',main[4]]
]);

export function guidePage(file, html, index) {
  const place = main.findIndex(([f]) => f === file);
  if (place < 0 && !branches.has(file)) return null;
  const heads = [...html.matchAll(/<h([1-4]) id="([^"]+)">([\s\S]*?)<\/h\1>/g)];
  const title = plain(heads[0][3]);
  const sections = [];
  const outlineLink = m => '<a href="#'+m[2]+'">'+escape(plain(m[3]))+'</a>';
  for (const [i,m] of heads.entries()) {
    // Search only the text that belongs under this heading, stopping at the next one.
    const body = html.slice(m.index+m[0].length, heads[i+1]?.index ?? html.length);
    if (m[1] === '2') sections.push({heading:m, children:[]});
    if (m[1] === '3' && sections.length) sections.at(-1).children.push(m);
    // Excerpts use contiguous prose from the guide. Keep formulas searchable
    // in the full text without exposing raw TeX in the result list.
    const passages = [...body.matchAll(/<p>([\s\S]*?)<\/p>/g)].flatMap(([,paragraph]) =>
      paragraph.split(/<span class="math-inline">[\s\S]*?<\/span>/g).flatMap((part,i,parts) => {
        const cutEnd = i+1<parts.length;
        let text=plain(part);
        if (cutEnd) text=text.replace(/([.!?])\s+[^.!?]{1,16}$/, '$1');
        const wordCount=text.match(/\p{L}+/gu)?.length ?? 0;
        if (wordCount<(i || cutEnd ? 7 : 4) || text.includes(' · ') || text.includes('Lean statement')) return [];
        return [(i?'… ':'')+text+(cutEnd && !/[.!?]$/.test(text)?' …':'')];
      }));
    const section = Number(m[1])>2 && sections.length ? plain(sections.at(-1).heading[3]) : '';
    index.push({title:plain(m[3]), page:title, section, href:file+'#'+m[2], text:plain(body), passages});
  }
  const headingLinks = html.replace(/(<h([2-4]) id="([^"]+)">)([\s\S]*?)(<\/h\2>)/g,
    (_,tag,level,id,content,end) => tag+content+'<a class="heading-link" href="#'+id+'" aria-label="'+
      escape('Copy link to '+plain(content))+'" title="Copy link to this heading"></a>'+end);
  const split = headingLinks.indexOf('</h1>')+5;
  let article = headingLinks.slice(split);
  // The Markdown edition keeps its in-text section lists. On Pages the rail supplies them.
  const start = article.indexOf('<h2');
  if (start >= 0) {
    const intro = article.slice(0,start).replace(/<(ul|p)>([\s\S]*?)<\/\1>/g,(all,tag,inner) => {
      const links = [...inner.matchAll(/<a href="#[^"]+">[\s\S]*?<\/a>/g)];
      if (links.length < 2) return all;
      const other = inner.replace(/<a href="#[^"]+">[\s\S]*?<\/a>|<\/?li>|[\s·]/g,'');
      return other ? all : '<'+tag+' class="guide-original-outline">'+inner+'</'+tag+'>';
    });
    article = intro+article.slice(start);
  }
  // Keep equation numbers outside the scrollable formula. A trailing range in
  // the overlap estimates can move as one unit to the next line on a phone.
  article = article.replace(/<div class="math-display">\\\[([\s\S]*?)\\\]<\/div>/g,(original,tex) => {
    const number = /\s*\\tag\{(\d+)\}$/.exec(tex);
    const formula = number ? tex.slice(0,number.index) : tex;
    const range = /,\s*\\qquad\s*(1\\le q&lt;\\infty[.,])$/.exec(formula);
    if (!number && !range) return original;
    const expression = range ? formula.slice(0,range.index+1) : formula;
    const tail = range ? '<span class="equation-condition">\\('+range[1]+'\\)</span>' : '';
    const label = number ? '<span class="equation-number">('+number[1]+')</span>' : '';
    return '<div class="guide-equation"><div class="equation-body"><div class="math-display">\\['+
      expression+'\\]</div>'+tail+'</div>'+label+'</div>';
  });
  const rail = '<aside class="guide-rail"><button class="guide-search-open" hidden type="button">Search guides</button>'+
    (sections.length ? '<details class="guide-outline" open><summary>On this page</summary><nav aria-label="On this page">'+
      sections.map(({heading,children}) => '<div class="outline-section">'+outlineLink(heading)+
        (children.length ? '<ul class="outline-children">'+children.map(m=>'<li>'+outlineLink(m)+'</li>').join('')+'</ul>' : '')+
        '</div>').join('')+'</nav></details>' : '')+'</aside>';
  const links = [];
  if (place > 0) links.push([main[place-1],'Previous']);
  if (place >= 0 && place+1 < main.length) links.push([main[place+1],'Next']);
  if (branches.has(file)) links.push([branches.get(file),'Return to']);
  const footer = '<nav class="guide-end" aria-label="Guide navigation">'+links.map(([[url,name],label]) =>
    '<a href="'+url+'">'+label+' · '+name+'</a>').join('')+'<a href="#'+heads[0][2]+'">Back to top ↑</a></nav>';
  return headingLinks.slice(0,split)+'<a class="guide-skip" href="#guide-text">Skip to guide text</a>'+rail+'<article class="guide-content" id="guide-text" tabindex="-1">'+article+footer+'</article>'+
    '<p class="guide-live" role="status" aria-live="polite"></p>'+
    '<dialog class="guide-search" aria-labelledby="guide-search-title"><form method="dialog"><label id="guide-search-title" for="guide-query">Search guides</label><button>Close</button></form>'+
    '<input id="guide-query" type="search" autocomplete="off" placeholder="Search by result, term or phrase">'+
    '<p class="search-status" role="status"></p><ul class="search-results"></ul></dialog>';
}
