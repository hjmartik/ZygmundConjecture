// Project Verso's token colors onto the original, line-addressable Lean source.
import { semanticData } from './semantic-data.mjs';

const paint = {
  keyword:'kw', sort:'kw', option:'kw', const:'ident', moduleName:'ident',
  var:'var', levelVar:'var', str:'lit', char:'lit', num:'lit',
  docComment:'comment', lineComment:'comment', blockComment:'comment', commentDelim:'comment'
};

function* tokens(index, key, steps) {
  const node = index.code[key];
  if (node.token) {
    const token = index.tokens[node.token.tok];
    const kind = typeof token.kind === 'string' ? token.kind : Object.keys(token.kind)[0];
    yield [token.content, token.kind.const?.isDef ? 'def' : paint[kind], token];
  } else if (node.seq) {
    for (const child of node.seq.highlights) yield* tokens(index, child, steps);
  } else if (node.text || node.unparsed) {
    yield [(node.text ?? node.unparsed).str];
  } else if (node.tactics || node.span) {
    if (node.tactics) steps.push(node.tactics);
    yield* tokens(index, (node.tactics ?? node.span).content, steps);
  } else if (!node.point) throw Error('Unknown Verso code node');
}

export function colors(source, verso) {
  const lines = source.split('\n');
  const starts = [];
  let pos = 0;
  for (const line of lines) { starts.push(pos); pos += line.length + 1; }
  // Verso counts Unicode code points; JavaScript indexes UTF-16 code units.
  function offset({line, column}) {
    return starts[line - 1] + [...lines[line - 1]].slice(0, column).join('').length;
  }
  const semantic = semanticData(source, verso.items);
  const spans = [];
  const unmatched = [];
  let previousEnd = 0;
  for (const item of verso.items.items) {
    if (!item.range) continue;
    const [start, end] = item.range.map(offset);
    // Verso may attach a preceding line comment to the next command.
    let cursor = Math.min(previousEnd, start);
    previousEnd = end;
    // Docstrings are rendered as prose by Verso. Preserve their raw delimiters and spelling.
    function gap(from, to) {
      for (let i = from; i < to;) {
        if (source.startsWith('--', i)) {
          const newline = source.indexOf('\n', i);
          const stop = newline < 0 ? to : Math.min(newline,to);
          spans.push([i,stop,'comment']);
          i = stop;
        } else if (source.startsWith('/-', i)) {
          const begin = i;
          let level = 1;
          i += 2;
          while (i < to && level) {
            if (source.startsWith('/-', i)) { level++; i += 2; }
            else if (source.startsWith('-/', i)) { level--; i += 2; }
            else i++;
          }
          spans.push([begin,Math.min(i,to),'comment']);
        } else i++;
      }
    }
    for (const part of item.code) {
      if (part.highlighted === undefined) continue;
      const steps = [];
      const pieces = [...tokens(verso.items, part.highlighted, steps)];
      const all = pieces.map(([s]) => s).join('');
      const raw = all.trim();
      if (!raw) continue;
      const at = source.indexOf(raw, cursor);
      if (at < 0 || at + raw.length > end) {
        unmatched.push([item.range[0].line, item.kind]);
        continue;
      }
      gap(cursor, at);
      let off = at - (all.length - all.trimStart().length);
      for (const step of steps) semantic.addStep(step);
      let line = Math.max(1, item.range[0].line - 1);
      while (line > 1 && starts[line - 1] > at) line--;
      for (const [s, style, token] of pieces) {
        const lo = Math.max(at, off), hi = Math.min(off+s.length, at+raw.length);
        while (line < starts.length && starts[line] <= lo) line++;
        if (lo < hi) {
          const tip = token && semantic.addTip(line, token);
          if (tip !== undefined) spans.push([lo,hi,style ?? null,tip]);
          else if (style) spans.push([lo,hi,style]);
        }
        off += s.length;
      }
      cursor = at + raw.length;
    }
    gap(cursor,end);
  }
  return {spans,unmatched,semantic:semantic.finish()};
}
