// Shared reading controls for the guides, source browser and doc-gen4 reference.
// SPDX-License-Identifier: Apache-2.0
import {copyFileSync} from 'node:fs';
import path from 'node:path';

export function writeReaderTheme(out) {
  for (const asset of ['reader-theme.css', 'reader-theme.js']) {
    copyFileSync(new URL(asset, import.meta.url), path.join(out, asset));
  }
}

function projectHeader(prefix, library) {
  const destinations = [
    ['main-statements.html', 'Main theorems'],
    ['supporting-statements.html', 'Supporting results'],
    ['definitions.html', 'Reading the Lean definitions'],
    ...(library ? [['library.html', 'Lean library']] : []),
    ['verifying.html', 'Verification'],
  ];
  return `<div class="reader-masthead" role="banner"><div class="reader-masthead-inner">
<a class="reader-home" href="${prefix}index.html">Zygmund and Rey in Lean</a>
<label class="reader-preference" hidden>Theme <select id="reader-theme"><option value="system">System</option><option value="light">Light</option><option value="dark">Dark</option></select></label>
<nav class="reader-nav" aria-label="Main navigation">${destinations.map(([file, label]) => `<a href="${prefix}${file}">${label}</a>`).join('')}</nav>
</div></div>`;
}

// doc-gen4 emits one span for each component of the fully qualified name.
function shortenModuleNavigation(html) {
  return html.replace(/<nav class="internal_nav">[\s\S]*?<\/nav>/, nav => {
    const entry = /(<div class="nav_link"><a class="break_within" href="#([^"]+)")>((?:<span class="name">[^<]*<\/span>\.?)+)<\/a>/g;
    const names = new Map();
    const suffixCounts = new Map();
    for (const [, , fullName, label] of nav.matchAll(entry)) {
      if (names.has(fullName)) continue;
      const components = [...label.matchAll(/<span class="name">([^<]*)<\/span>/g)].map(match => match[1]);
      names.set(fullName, components);
      for (let i = 0; i < components.length; i++) {
        const suffix = components.slice(i).join('.');
        suffixCounts.set(suffix, (suffixCounts.get(suffix) ?? 0) + 1);
      }
    }
    return nav.replace(entry, (_, opening, fullName) => {
      const components = names.get(fullName);
      let start = components.length - 1;
      while (start > 0 && suffixCounts.get(components.slice(start).join('.')) !== 1) start--;
      const label = components.slice(start).map(part => {
        const words = part.replace(/(\p{Ll}|\d)(?=\p{Lu})|(\p{Lu})(?=\p{Lu}\p{Ll})/gu, '$&<wbr>');
        return `<span class="name">${words}</span>`;
      }).join('.<wbr>');
      return `${opening} title="${fullName}">${label}</a>`;
    });
  });
}

// prefix points from this HTML file to the site root, including its trailing slash.
export function applyReaderTheme(html, prefix, kind, {library = true} = {}) {
  if (!/^(?:\.\.\/)*$/.test(prefix)) throw Error('Invalid site-root prefix');
  // Refresh an already generated API toolbar as well as a clean doc-gen4 page.
  if (kind === 'api') {
    html = html.replace(/<h1>(<label for="nav_toggle"[^>]*>[\s\S]*?<\/label>)<a href="[^"]+">Lean library<\/a><\/h1>/, '$1');
  }
  if (html.includes(' data-reader-view="')) return html;
  const frame = kind === 'api' && html.includes('<base target="_parent"');
  if (!frame && !html.includes('<header>')) return html; // doc-gen4 find and redirect pages
  const view = frame ? 'tree' : kind === 'api' ? 'api' : 'guide';
  html = html.replace('<html ', `<html data-reader-view="${view}" `)
    // Execute the small local bootstrap before stylesheets or visible content.
    .replace(/<link\b/, `<script src="${prefix}reader-theme.js"></script><link`)
    .replace('</head>', `<link rel="stylesheet" href="${prefix}reader-theme.css"></head>`);

  if (frame) {
    return html.replace(/<script\b[^>]*src="[^"]*\/color-scheme\.js"><\/script>/, '')
      .replace(/<div id="settings"[^>]*>[\s\S]*?<\/form><\/div>/, '');
  }
  const masthead = projectHeader(prefix, library);
  if (kind !== 'api') return html.replace(/<header>[\s\S]*?<\/header>/, () => masthead);
  return shortenModuleNavigation(html).replace('<header>', () => masthead + '<header class="reader-tools" aria-label="Declaration reference">')
    .replace('<input id="nav_toggle" type="checkbox"', '<input id="nav_toggle" type="checkbox" aria-label="Module navigation" aria-controls="reader-module-tree"')
    .replace('<label for="nav_toggle"></label>', '<label for="nav_toggle" title="Module navigation"><span>Modules</span></label>')
    .replace('<form id="search_form">', '<form id="search_form" role="search">')
    .replace('<input type="text" name="q"', '<input type="text" aria-label="Search declarations" placeholder="Search declarations" name="q"')
    .replace('<nav class="nav"><iframe ', '<nav class="nav" id="reader-module-tree" aria-label="Module tree"><iframe title="Lean modules" ')
    .replace('<nav class="internal_nav">', '<nav class="internal_nav" aria-label="In this module">');
}
