// SPDX-License-Identifier: Apache-2.0
import {cpSync} from 'node:fs';
import path from 'node:path';

export const mathJaxDirectory = 'vendor/mathjax-3.2.2';
export const mathJaxScript = mathJaxDirectory + '/tex-svg.js';

export function copyMathJax(output) {
  cpSync(new URL('./mathjax-menu.js', import.meta.url), path.join(output, 'mathjax-menu.js'));
  cpSync(new URL('./' + mathJaxDirectory + '/', import.meta.url), path.join(output, mathJaxDirectory), {recursive:true});
}

// Both freshly generated doc-gen4 pages and earlier staged pages can enter a site build.
export function localizeMathJax(html, sitePrefix) {
  if (html.includes('src="' + sitePrefix + 'mathjax-menu.js"')) return html;
  const scripts = '<script defer src="' + sitePrefix + 'mathjax-menu.js"></script>' +
    '<script defer src="' + sitePrefix + mathJaxScript + '"></script>';
  return html.replace(/<script\b[^>]*?\bsrc="(?:[.\/]*vendor\/mathjax-3\.2\.2\/tex-svg|https:\/\/cdn\.jsdelivr\.net\/npm\/mathjax@(?:3\/es5\/tex-mml-chtml|3\.2\.2\/es5\/tex-svg))\.js"[^>]*><\/script>/g, scripts);
}

// Doc-gen4 may include TeX in docstrings. Its module titles and link attributes
// also contain notation, which is not renderable page text.
export function referenceMathJax(html, prefix, fromApi) {
  const main = html.match(/<main\b[^>]*>([\s\S]*?)<\/main>/i)?.[1] ?? '';
  const text = main.replace(/<(pre|code|script|style)\b[^>]*>[\s\S]*?<\/\1>/gi,'').replace(/<[^>]+>/g,'');
  const needsMath = /\$[\s\S]*?\$|\\\(|\\\[|<math\b/i.test(text) || /<math\b/i.test(main);
  if (!needsMath) return html.replace(/<script\b[^>]*src="[^"]*\/(?:mathjax-config|mathjax-menu|tex-svg)\.js"[^>]*><\/script>/gi,'');
  const localized = localizeMathJax(html,prefix);
  if (localized.includes(mathJaxScript)) return localized;
  return localized.replace('</head>', '<script defer src="'+fromApi+'mathjax-config.js"></script>'+
    '<script defer src="'+prefix+'mathjax-menu.js"></script><script defer src="'+prefix+mathJaxScript+'"></script></head>');
}
