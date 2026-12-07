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
