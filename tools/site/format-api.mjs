import fs from 'node:fs';
import path from 'node:path';
import {linkApiUpstream,pinnedModuleLink} from './api-upstream.mjs';
import {localizeMathJax} from './mathjax.mjs';
import {localSourceLinks} from './api-source-links.mjs';

export function formatApi(doc,github,inventory,exe) {
  function adjustPages(folder) {
    for (const entry of fs.readdirSync(folder, { withFileTypes: true })) {
      const target = path.join(folder, entry.name);
      if (entry.isDirectory()) { adjustPages(target); continue; }
      if (!entry.name.endsWith('.html')) continue;
      const back = path.relative(folder, doc).split(path.sep).filter(Boolean);
      const library = [...back, '..', 'library.html'].join('/');
      let html = localSourceLinks(fs.readFileSync(target, 'utf8'), folder, doc, github, inventory);
      html = localizeMathJax(linkApiUpstream(html), '../'.repeat(back.length + 1));
      // External imports open the source version used in this release.
      html = html.replace(/href="([^"#]+\.html)(#[^"]*)?"/g, (attr, href, fragment) => {
        if (/^(?:[a-z]+:|\/)/i.test(href)) return attr;
        const dest = path.resolve(folder, href);
        const rel = path.relative(doc, dest).split(path.sep).join('/');
        if (fs.existsSync(dest) || !/^(?:Init|Lean|Std|Mathlib)(?:\/|\.html$)/.test(rel)) return attr;
        const pinned = pinnedModuleLink(rel);
        return pinned && !fragment ? 'href="' + pinned + '"' : attr;
      });
      html = html.replaceAll('.//declarations/', './declarations/').replace('<span>Documentation</span>', '<a href="' + library + '">Lean library</a>')
        .replace('<script defer="true" src="https://cdnjs.cloudflare.com/polyfill/v3/polyfill.min.js?features=es6"></script>', '');
      if (html.includes('href="#top"') && !html.includes('id="top"')) html = html.replace('<body>', '<body id="top">');
      fs.writeFileSync(target, html);
    }
  }
  adjustPages(doc);
  const style = path.join(doc, 'style.css');
  fs.writeFileSync(style, fs.readFileSync(style, 'utf8')
    .replace(/^@import url\('https:\/\/cdnjs\.cloudflare\.com\/[^']+'\);\r?\n/gm, '')
    .replaceAll("'Lato Medium'", 'system-ui, sans-serif')
    .replaceAll("'JuliaMono', monospace", 'ui-monospace, monospace'));
  const searchData = path.join(doc, 'declaration-data.js');
  fs.writeFileSync(searchData, fs.readFileSync(searchData, 'utf8')
    .replace('${SITE_ROOT}/declarations/', '${SITE_ROOT}declarations/'));
  const notices = path.join(doc, 'licenses');
  fs.mkdirSync(notices, { recursive: true });
  fs.copyFileSync(path.resolve(path.dirname(exe), '../../../LICENSE'), path.join(notices, 'doc-gen4.txt'));
  fs.writeFileSync(path.join(notices, 'README.txt'),
    'Pages generated with doc-gen4 (Apache-2.0), revision b3ed25bf7905565f793c47f2a13737d742d96f14.\n' +
    'Local adaptations cover equation length, links to upstream declarations, source navigation, fonts and MathJax.\n');
}
