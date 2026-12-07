// Emit real fragment targets for the line ranges linked from declaration pages.
import fs from 'node:fs';
import path from 'node:path';

export function apiRanges(out) {
  const ranges = new Map();
  const root = path.join(out,'source');
  function walk(folder) {
    for (const item of fs.readdirSync(folder,{withFileTypes:true})) {
      const file = path.join(folder,item.name);
      if (item.isDirectory()) { walk(file); continue; }
      if (!file.endsWith('.html')) continue;
      const html = fs.readFileSync(file,'utf8');
      for (const match of html.matchAll(/href="([^":#?]+\.lean\.html)#L(\d+)-L(\d+)"/g)) {
        const target = path.resolve(folder,match[1]);
        const rel = path.relative(root,target).replaceAll(path.sep,'/').slice(0,-5);
        if (rel.startsWith('../') || path.isAbsolute(rel)) continue;
        if (!ranges.has(rel)) ranges.set(rel,new Map());
        const lines = ranges.get(rel);
        const first = +match[2], last = +match[3];
        if (!(first > 0 && first <= last)) throw Error('Invalid declaration range in '+file);
        if (!lines.has(first)) lines.set(first,new Set());
        lines.get(first).add(last);
      }
    }
  }
  if (fs.existsSync(path.join(out,'api'))) walk(path.join(out,'api'));
  return ranges;
}
export function attachRangeAnchors(html, lines, total) {
  if (!lines) return html;
  for (const [first, ends] of lines) {
    const open = '<span class="line" id="L'+first+'">';
    if (!html.includes(open) || Math.max(...ends) > total) throw Error('Invalid source range at line '+first);
    const marks = [...ends].sort((a,b)=>a-b).map(end => '<span aria-hidden="true" class="line-range-anchor" id="L'+first+'-L'+end+'"></span>');
    html = html.replace(open, open + marks.join(''));
  }
  return html;
}
