// Render original lines at the UTF-16 offsets recorded in the source index.
import path from 'node:path';
import { createHash } from 'node:crypto';
import { semanticChunk } from './semantic-data.mjs';

const escape = text => text.replaceAll('&', '&amp;').replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;').replaceAll('"', '&quot;');

export function renderSource(file, source, index, entry, identities) {
  if (!entry || createHash('sha256').update(source).digest('hex') !== entry.sha256) {
    throw Error('Source browser index needs rebuilding for ' + file);
  }
  const {colors, links} = entry;
  const stepLines = new Set(entry.stepLines);
  const addresses = new Map();
  function address(target) {
    if (!addresses.has(target)) {
      if (target < 0) {
        const [url] = index.upstream[-1-target];
        if (!url?.startsWith('https://')) throw Error('Invalid upstream reference');
        addresses.set(target, escape(url));
      } else {
        const [fileIndex, line] = index.targets[target];
        const other = index.files[fileIndex];
        const relative = other === file ? '' : path.posix.relative(path.posix.dirname(file), other) + '.html';
        addresses.set(target, escape(relative + '#L' + line));
      }
    }
    return addresses.get(target);
  }

  let identityIndex = 0;
  let colorIndex = 0;
  let linkIndex = 0;
  let offset = 0;
  return source.split('\n').map((line, i) => {
    const start = offset;
    const end = start + line.length;
    let content = '';
    let currentTarget = null;
    while (offset < end) {
      while (colorIndex < colors.length && colors[colorIndex][1] <= offset) colorIndex++;
      while (linkIndex < links.length && links[linkIndex][1] <= offset) linkIndex++;
      while (identityIndex < identities.length && identities[identityIndex][1] <= offset) identityIndex++;
      const identity = identities[identityIndex];
      const color = colors[colorIndex];
      const link = links[linkIndex];
      let stop = end;
      for (const span of [color, link, identity]) {
        if (span) stop = Math.min(stop, span[0] > offset ? span[0] : span[1]);
      }
      const target = link && link[0] <= offset ? link[2] : null;
      if (currentTarget !== target) {
        if (currentTarget !== null) content += '</a>';
        if (target !== null) {
          const name = target < 0 ? index.upstream[-1-target][1] : null;
          const attribute = name ? ' data-upstream-name="' + escape(name) + '"' : '';
          content += '<a class="lean-ref" href="' + address(target) + '"' + attribute + '>';
        }
        currentTarget = target;
      }
      const text = escape(line.slice(offset - start, stop - start));
      const symbol = identity && identity[0] <= offset ? ' data-symbol="' + identity[2] + '"' : '';
      if (color && color[0] <= offset) {
        const style = color[2] ? ' class="lean-' + color[2] + '"' : '';
        const tip = color[3] !== undefined ? ' data-tip="' + color[3] + '"' : '';
        content += '<span' + style + tip + symbol + '>' + text + '</span>';
      } else content += symbol ? '<span' + symbol + '>' + text + '</span>' : text;
      offset = stop;
    }
    if (currentTarget !== null) content += '</a>';
    offset = end + 1;
    const number = i + 1;
    const step = stepLines.has(number)
      ? '<button type="button" class="lean-step" data-goals="' + semanticChunk(number) + '" title="Show proof state" aria-label="Proof state on line ' + number + '" aria-controls="lean-goals" aria-expanded="false"></button>'
      : '';
    return `<span class="line" id="L${number}"><a class="number" href="#L${number}" aria-label="Line ${number}">${number}</a>${step}${content}</span>`;
  }).join('');
}
