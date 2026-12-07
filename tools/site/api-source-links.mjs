// Convert doc-gen4 source ranges to the existing line anchors in the Pages source browser.
import path from 'node:path';

export function localSourceLinks(html, folder, apiRoot, github, modules) {
  return html.replace(/href="([^"]+)"/g, (attr, href) => {
    if (!href.startsWith(github)) return attr;
    const match = /^([\w/]+)\.lean(?:#L(\d+)(?:-L(\d+))?)?$/.exec(href.slice(github.length));
    if (!match || !Object.hasOwn(modules, match[1].replaceAll('/', '.'))) return attr;
    const local = path.join(apiRoot, '../source/lean', match[1] + '.lean.html');
    return 'href="' + path.relative(folder, local).split(path.sep).join('/') +
      (match[2] ? '#L' + match[2] + (match[3] && match[3] !== match[2] ? '-L' + match[3] : '') : '') + '"';
  });
}
