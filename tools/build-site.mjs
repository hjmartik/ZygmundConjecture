import {copyMathJax,localizeMathJax,mathJaxScript} from './site/mathjax.mjs';
import {guidePage} from './site/guide-navigation.mjs';
// Generate the small static project website. SPDX-License-Identifier: Apache-2.0
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {applyReaderTheme,writeReaderTheme} from './site/reader-theme.mjs';
import {writeSemanticAssets,semanticControls} from './site/semantic-assets.mjs';
import {loadProofNavigation,decorateProofApi,proofModuleStatements} from './site/proof-navigation.mjs';
import {apiRanges,attachRangeAnchors} from './site/source-ranges.mjs';
import {renderSource} from './site/render-source.mjs';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
if (args.includes('--help')) {
  console.log('node tools/build-site.mjs --marked-module .tools/site/node_modules/marked/lib/marked.esm.js');
  process.exit(0);
}
if (args.length !== 2 || args[0] !== '--marked-module') throw Error('Use --help for the build command');
const markedPath = path.resolve(args[1]);
const metadata = JSON.parse(fs.readFileSync(path.resolve(path.dirname(markedPath), '../package.json'), 'utf8'));
if (metadata.name !== 'marked' || metadata.version !== '17.0.5') throw Error('Use marked 17.0.5');
const {Marked} = await import(pathToFileURL(markedPath).href);
const out = path.join(root, 'docs');
fs.mkdirSync(out, {recursive:true});
const hasLibraryDocs = fs.existsSync(path.join(out, 'api/index.html')) &&
  fs.existsSync(path.join(out, 'api/Zygmund/Statements/MainStatements.html'));
copyMathJax(out);
writeReaderTheme(out);
writeSemanticAssets(out);
fs.copyFileSync(new URL('./site/source-range.js',import.meta.url), path.join(out,'source-range.js'));
fs.writeFileSync(path.join(out,'api-tips.json'),gunzipSync(fs.readFileSync(new URL('./site/api-tips.json.gz',import.meta.url))));
const proofNavigation = hasLibraryDocs ? loadProofNavigation(root) : null;
if (hasLibraryDocs) {
  const api = path.join(out,'api');
  for (const asset of ['api-tips.js','api-tips.css']) fs.copyFileSync(new URL('./site/'+asset,import.meta.url),path.join(out,asset));
  decorateProofApi(proofNavigation,api);
  function themeApi(folder) {
    for (const entry of fs.readdirSync(folder,{withFileTypes:true})) {
      const file = path.join(folder,entry.name);
      if (entry.isDirectory()) { themeApi(file); continue; }
      if (!entry.name.endsWith('.html')) continue;
      const prefix = '../'.repeat(path.relative(out,folder).split(path.sep).length);
      const before = fs.readFileSync(file,'utf8');
      // doc-gen4's upstream anchors carry both the moving reference and the pinned source.
      // Give them the same primary destination as the corresponding source tokens.
      const linked = before.replace(/<a class="upstream-ref" [^>]*>/g, tag => {
        const source = / data-upstream-source="([^"]+)"/.exec(tag)?.[1];
        if (!source) throw Error('Upstream declaration without a pinned source in '+file);
        return tag.replace(/ href="[^"]+"/, () => ' href="'+source+'"')
          .replace(', current Mathlib documentation"', ', pinned source"');
      });
      let themed = applyReaderTheme(localizeMathJax(linked,prefix),prefix,'api');
      if (themed.includes('class="decl"')) {
        const tipsScript = '<script defer src="'+prefix+'api-tips.js"></script>';
        if (!themed.includes(tipsScript)) {
          themed = themed.replace('</head>','<link rel="stylesheet" href="'+prefix+'api-tips.css">'+tipsScript+'</head>');
        }
        const docScript = '<script defer src="'+prefix+'reader-doc.js"></script>';
        if (!themed.includes(docScript)) themed = themed.replace(tipsScript,docScript+tipsScript);
      }
      if (themed !== before) fs.writeFileSync(file,themed);
    }
  }
  themeApi(api);
}
const sourceRanges = apiRanges(out);
const pages = new Map([
  ['README.md', 'index.html'], ['MAIN-STATEMENTS.md', 'main-statements.html'],
  ['SUPPORTING-STATEMENTS.md', 'supporting-statements.html'],
  ['supporting/MARTINGALE.md', 'martingale-estimates.html'],
  ['supporting/COUNTING.md', 'counting-principle.html'],
  ['supporting/CONTINUOUS.md', 'continuous-estimates.html'],
  ['lean/Zygmund/Statements/DEFINITIONS.md', 'definitions.html'],
  ['VERIFYING.md', 'verifying.html'], ['verification/LINUX-SETUP.md', 'linux-setup.html'],
  ['verification/PACKAGING-TESTS.md', 'packaging-tests.html'],
  ['lean/THIRD_PARTY.md', 'third-party.html'], ['SITE.md', 'site.html']
]);
const escape = s => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
const slug = s => s.toLowerCase().replace(/<[^>]*>/g, '').replace(/[^\p{L}\p{N}\s_-]/gu, '').trim().replace(/\s/g, '-');
const css = `:root{color-scheme:light;--ink:#202c35;--muted:#52626e;--link:#176577;--rule:#dce3e6}
*{box-sizing:border-box}html{scroll-behavior:smooth;scroll-padding-top:2rem}body{margin:0;color:var(--ink);background:#fff;font:17px/1.7 Georgia,'Times New Roman',serif}
a{color:var(--link);text-underline-offset:.18em}a:hover{color:#103f4c}a:focus-visible{outline:2px solid var(--link);outline-offset:4px}
header,main,footer{max-width:940px;margin:auto;padding:0 28px}header{padding-top:26px;padding-bottom:20px;border-bottom:1px solid var(--rule);font:14px/1.8 system-ui,sans-serif}
nav{display:flex;gap:22px;flex-wrap:wrap}nav a{text-decoration:none}main{padding-top:36px;padding-bottom:50px}h1,h2,h3{line-height:1.25;font-weight:normal;color:#182a35}
h1{font-size:2.35rem;margin:0 0 1.3rem;letter-spacing:-.025em}h2{font-size:1.55rem;margin:2.25rem 0 1rem;padding-top:.15rem}h3{font-size:1.18rem;margin-top:1.8rem}
p{margin:1rem 0}ul,ol{padding-left:1.5rem}li{margin:.35rem 0}strong{font-weight:600}code{font: .86em/1.5 ui-monospace,SFMono-Regular,Consolas,monospace;overflow-wrap:anywhere}
pre{background:#f5f7f8;padding:18px 20px;border:1px solid var(--rule);border-radius:4px;overflow:auto;line-height:1.5}pre code{overflow-wrap:normal}
table{width:100%;border-collapse:collapse;font-size:.91em;margin:1.4rem 0}th{text-align:left;font-weight:600;background:#f7f9fa}td,th{padding:10px 12px;vertical-align:top;border-bottom:1px solid var(--rule)}
blockquote{margin:1.5rem 0;border-left:3px solid var(--rule);padding-left:1.2rem;color:var(--muted)}footer{border-top:1px solid var(--rule);padding-top:20px;padding-bottom:35px;color:var(--muted);font:13px/1.8 system-ui,sans-serif}
.math-display{overflow-x:auto;padding:.3rem 0}.source{max-width:none;font-size:13px}.source .line{display:block;min-height:1.5em}.source .line:target{background:#fff2bc}.source .number{display:inline-block;width:4em;padding-right:1em;text-align:right;color:#616e77;text-decoration:none;user-select:none}
.source-page{max-width:1240px}.source-page h1{overflow-wrap:anywhere;margin:0 0 .2em}
.breadcrumbs{position:sticky;top:0;z-index:1;display:block;overflow-x:auto;background:#fff;border-bottom:1px solid var(--rule);margin:0 0 1.25rem;font:14px/1.5 system-ui,sans-serif}
.breadcrumbs ol{display:flex;align-items:center;gap:.55em;width:max-content;list-style:none;margin:0;padding:.65rem .25rem}
.breadcrumbs li{margin:0}.breadcrumbs a{text-decoration:underline}.breadcrumbs .separator{color:var(--muted)}
.source .line{scroll-margin-top:2.8rem}
.folder-entries{list-style:none;padding:0}.folder-entries li{border-bottom:1px solid var(--rule);margin:0}.folder-entries a{display:block;padding:.4em .15em;width:fit-content;overflow-wrap:anywhere;font-family:ui-monospace,monospace;font-size:.9em}

.source-actions{font:14px/1.6 system-ui,sans-serif;margin:1rem 0}.source-actions a{text-decoration:underline}
.source{font:14px/1.65 ui-monospace,SFMono-Regular,Consolas,monospace;background:#fafbfc;tab-size:2}
.source code{font:inherit}
html:has(.source-page){scroll-behavior:auto}
.source .line{position:relative;padding-inline-start:calc(4em + 4ch);text-indent:-4ch;white-space:pre-wrap;overflow-wrap:anywhere}
.source .number{position:absolute;inset-inline-start:0;top:0;text-indent:0}
.source .lean-step{text-indent:0}
.source .lean-kw{color:#713b82}.source .lean-lit{color:#8d451b}.source .lean-comment{color:#52655d;font-style:italic}
.source .lean-def{color:#184f68;font-weight:600}.source .lean-ident{color:#214f68}.source .lean-var{color:#313947}
.source .lean-ref{color:#00516a;text-decoration:underline dotted #547987;text-underline-offset:.2em}
.source .lean-ref span{color:inherit}
.source .lean-ref:hover,.source .lean-ref:focus-visible{text-decoration:underline solid;color:#123f52;background:#e7eff2}
@media(max-width:600px){.source .lean-ident{word-break:break-all}body{font-size:16px}header,main,footer{padding-left:18px;padding-right:18px}h1{font-size:1.9rem}nav{gap:14px}td,th{padding:8px 6px}table{font-size:.8em}pre{padding:12px}}
.source .line:has(.line-range-anchor:target),.source .line.source-range{background:var(--target,#f4ebc7);box-shadow:inset 3px 0 var(--link)}
.source .line{scroll-margin-block-start:3.5rem}.line-range-anchor{scroll-margin-block-start:3.5rem}.statement-links{margin-block:1rem}
@media print{nav{display:none}body{font-size:11pt}a{color:inherit;text-decoration:none}pre,table{break-inside:avoid}}`;
fs.writeFileSync(path.join(out, 'style.css'), css + '\n');
const shell = (title, content, prefix='', {math = true} = {}) => applyReaderTheme(`<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${escape(title)} · Zygmund and Rey in Lean</title>
<meta name="description" content="Lean 4 formalization of proofs of the Zygmund conjecture and Rey’s exponential integrability conjecture, with theorem statements and reproducible verification.">
<link rel="stylesheet" href="${prefix}style.css">
${math ? `<script>window.MathJax={tex:{inlineMath:[['\\\\(','\\\\)']],displayMath:[['\\\\[','\\\\]']]},svg:{fontCache:'local'},options:{skipHtmlTags:['script','noscript','style','textarea','pre','code']}};</script>
<script defer src="${prefix}mathjax-menu.js"></script>
<script defer src="${prefix}${mathJaxScript}"></script>` : ''}
</head><body><header><nav aria-label="Main navigation">
<a href="${prefix}index.html">Overview</a><a href="${prefix}main-statements.html">Main theorems</a>
<a href="${prefix}supporting-statements.html">Supporting results</a>
<a href="${prefix}definitions.html">Reading the Lean definitions</a>${hasLibraryDocs ? `<a href="${prefix}library.html">Lean library</a>` : ''}
<a href="${prefix}verifying.html">Verification</a>
</nav></header><main>${content}</main><footer>Henri Martikainen · Lean 4 and Mathlib · <a href="${prefix}third-party.html">Apache-2.0 &amp; acknowledgments</a></footer></body></html>\n`,prefix,'guide',{library:hasLibraryDocs});

const inventory = JSON.parse(fs.readFileSync(path.join(root, 'verification/SOURCE-MANIFEST.json'), 'utf8')).sha256;

// The library landing page represents lean/. The four verification sources form
// one additional branch, drawn from their actual location in the release.
const libraryRoot = 'lean';
const comparatorFolder = 'verification/comparator';
const folderPage = folder => folder === libraryRoot ? 'library.html' : 'source/' + folder + '/index.html';
const folderName = folder => folder === comparatorFolder ? 'Verification sources' : path.posix.basename(folder);
const parentFolder = item => item === comparatorFolder ? libraryRoot : path.posix.dirname(item);
const hrefFrom = (page, target) => escape(path.posix.relative(path.posix.dirname(page), target));

const folders = new Map([[libraryRoot, {directories: [], files: []}]]);
function registerFolder(folder) {
  if (folders.has(folder)) return folders.get(folder);
  const parent = registerFolder(parentFolder(folder));
  parent.directories.push(folder);
  const children = {directories: [], files: []};
  folders.set(folder, children);
  return children;
}
for (const file of Object.keys(inventory).sort()) {
  if (!file.startsWith('lean/') && !file.startsWith(comparatorFolder + '/')) throw Error('Unknown source root: ' + file);
  registerFolder(parentFolder(file)).files.push(file);
}

function breadcrumbs(item, page) {
  const parts = [`<li><span aria-current="page">${escape(folderName(item))}</span></li>`];
  let parent = parentFolder(item);
  while (parent !== libraryRoot) {
    parts.unshift(`<li><a href="${hrefFrom(page, folderPage(parent))}">${escape(folderName(parent))}</a></li>`);
    parent = parentFolder(parent);
  }
  parts.unshift(`<li><a href="${hrefFrom(page, 'library.html')}">Lean library</a></li>`);
  return `<nav class="breadcrumbs" aria-label="Breadcrumb"><ol>${parts.join('<li class="separator" aria-hidden="true">›</li>')}</ol></nav>`;
}

for (const [folder, children] of folders) {
  const page = folderPage(folder);
  const isRoot = folder === libraryRoot;
  const title = isRoot ? 'Browse the Lean library' : folderName(folder);
  const content = [];
  if (!isRoot) content.push(breadcrumbs(folder, page));
  content.push(`<h1>${escape(title)}</h1>`);
  if (isRoot && hasLibraryDocs) content.push(`<h2>Independent specification</h2>
<p>The declaration reference covers the <a href="api/Zygmund/Statements/MainStatements.html">independent specification</a>.
<a href="api/search.html">Search declarations and their public proofs</a>, or browse the source folders below.</p>`);
  const directories = children.directories.sort((a,b) => folderName(a).localeCompare(folderName(b), 'en'));
  for (const [heading, entries] of [['Folders', directories], ['Files', children.files]]) {
    if (!entries.length) continue;
    const rows = entries.map(entry => {
      const target = folders.has(entry) ? folderPage(entry) : 'source/' + entry + '.html';
      return `<li><a href="${hrefFrom(page, target)}">${escape(folderName(entry))}</a></li>`;
    });
    content.push(`<h2>${heading}</h2><ul class="folder-entries">${rows.join('')}</ul>`);
  }
  const dest = path.join(out, page);
  fs.mkdirSync(path.dirname(dest), {recursive: true});
  fs.writeFileSync(dest, shell(title, content.join('\n'), isRoot ? '' : '../'.repeat(page.split('/').length - 1), {math:false}));
}

const copied = new Set();
function localLink(href, from) {
  if (/^(https?:|mailto:|#)/.test(href)) return href;
  const [raw, fragment=''] = href.split('#');
  const relative = path.posix.normalize(path.posix.join(path.posix.dirname(from), raw));
  if (relative.startsWith('../') || path.isAbsolute(relative)) throw Error('Escaping link: ' + href);
  if (!fs.existsSync(path.join(root, relative))) throw Error('Missing link: ' + relative);
  if (hasLibraryDocs && relative.replace(/\/$/, '') === 'lean/Zygmund' && !fragment) {
    return 'library.html';
  }
  const folder = relative.replace(/\/$/, '');
  if (!fragment && folder.startsWith('lean/') && folders.has(folder)) return folderPage(folder);
  // Folders outside the source browser open on GitHub.
  if (fs.statSync(path.join(root, relative)).isDirectory()) {
    return 'https://github.com/hjmartik/ZygmundConjecture/tree/main/' +
      relative.split('/').map(encodeURIComponent).join('/') + (fragment ? '#' + fragment : '');
  }
  let target;
  if (relative.startsWith('tools/site/vendor/')) target = relative.slice('tools/site/'.length);
  else if (pages.has(relative)) target = pages.get(relative);
  else if (Object.hasOwn(inventory, relative)) target = 'source/' + relative + '.html';
  else {
    target = 'files/' + relative;
    if (!copied.has(relative)) {
      const dest = path.join(out, target);
      fs.mkdirSync(path.dirname(dest), {recursive:true});
      fs.copyFileSync(path.join(root, relative), dest);
      copied.add(relative);
    }
  }
  return target + (fragment ? '#' + fragment : '');
}

const guideIndex = [];
for (const file of ['guide-reader.css','guide-reader.js']) fs.copyFileSync(new URL('./site/'+file,import.meta.url),path.join(out,file));
for (const [source, destination] of pages) {
  const equations = [];
  let text = fs.readFileSync(path.join(root, source), 'utf8');
  // Protect GitHub's math fences and inline delimiters before parsing Markdown.
  // Leave code fences and spans literal. Also recognize dollar-delimited math.
  text = text.replace(
    /^```([^\n]*)\n([\s\S]*?)^```[ \t]*$|\$\$([\s\S]*?)\$\$|\$`([^`\n]+)`\$|(`[^`\n]*`)|\$([^$\n]+)\$/gm,
    (whole, language, fenced, dollarDisplay, protectedInline, code, inline) => {
      if (language !== undefined && language.trim() !== 'math' || code !== undefined) return whole;
      const display = fenced !== undefined || dollarDisplay !== undefined;
      const value = fenced ?? dollarDisplay ?? protectedInline ?? inline;
      const id = equations.length;
      equations.push({value, display});
      return display ? `\n\nRZMATH${id}END\n\n` : `RZMATH${id}END`;
    }
  );
  const parser = new Marked({gfm:true, renderer:{
    heading(token) {
      const title = token.text.replace(/RZMATH(\d+)END/g, (_, i) => equations[Number(i)].value);
      const id = slug(title.normalize('NFD').replace(/\p{M}/gu, '').replace(/\p{Pd}/gu, '-'));
      const previous = slug(title);
      const alias = previous === id ? '' : `<span id="${previous}" class="heading-alias" aria-hidden="true"></span>`;
      return `<h${token.depth} id="${id}">${alias}${this.parser.parseInline(token.tokens)}</h${token.depth}>\n`;
    },
    link(token) {return `<a href="${escape(localLink(token.href, source))}">${this.parser.parseInline(token.tokens)}</a>`;}
  }});
  let html = parser.parse(text);
  equations.forEach(({value, display}, i) => {
    const token = `RZMATH${i}END`;
    if (display) {
      // GitHub shows the trailing number as ordinary math. Pages aligns it at the margin.
      const tex = value.trim().replace(/\\qquad\\text\{\(([1-9]\d*)\)\}$/, '\\tag{$1}');
      html = html.replace(`<p>${token}</p>`, () => `<div class="math-display">\\[${escape(tex)}\\]</div>`);
    } else {
      html = html.replaceAll(token, `<span class="math-inline">\\(${escape(value)}\\)</span>`);
    }
  });
  if (/RZMATH\d+END/.test(html)) throw Error('Unrendered math placeholder');
  const title = fs.readFileSync(path.join(root, source), 'utf8').match(/^# (.+)$/m)[1];
  if (destination === 'third-party.html') {
    html += '<h2 id="website-software">Website software</h2><p><a href="site.html#website-software">Renderer and tooling notices</a></p>';
  }
  const guide = guidePage(destination,html,guideIndex);
  let page = shell(title,guide ?? html,'',{math:equations.length > 0});
  if (guide) page = page.replace('<main>','<main class="guide-layout">').replace('</head>',
    '<link rel="stylesheet" href="guide-reader.css"><script defer src="guide-reader.js"></script></head>');
  fs.writeFileSync(path.join(out,destination),page);
}
fs.writeFileSync(path.join(out,'guide-search.json'),JSON.stringify(guideIndex));
// Preserve the published address of the former specification index.
fs.writeFileSync(path.join(out, 'mathlib-only.html'), `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Reading the Lean definitions</title>
<meta http-equiv="refresh" content="0; url=definitions.html"></head>
<body><a href="definitions.html">Reading the Lean definitions</a></body></html>\n`);
const sourceIndex = JSON.parse(gunzipSync(fs.readFileSync(path.join(root,'tools/site/source-index.json.gz'))));
const indexed = new Map(sourceIndex.files.map((file,i) => [file, sourceIndex.entries[i]]));
if (sourceIndex.version !== 2 || indexed.size !== Object.keys(inventory).length)
  throw Error('Source browser index differs from the source inventory');
for (const relative of Object.keys(inventory)) {
  const filename = 'source/' + relative + '.html';
  const destination = path.join(out, filename);
  const depth = path.posix.dirname(filename).split('/').length;
  const source = fs.readFileSync(path.join(root, relative), 'utf8');

  fs.mkdirSync(path.dirname(destination), {recursive:true});
  const entry = indexed.get(relative);
  const html = attachRangeAnchors(renderSource(relative, source, sourceIndex, entry, destination), sourceRanges.get(relative), source.split('\n').length);
  const prefix = '../'.repeat(depth);
  const apiPage = 'api/' + relative.slice('lean/'.length, -'.lean'.length) + '.html';
  const declarations = hasLibraryDocs && relative.startsWith('lean/') && relative.endsWith('.lean') &&
    fs.existsSync(path.join(out, apiPage))
      ? `<a href="${prefix}${escape(apiPage)}">Declarations in this module</a>` : '';
  const github = 'https://github.com/hjmartik/ZygmundConjecture/blob/' + sourceIndex.revision + '/' + relative;
  const title = path.posix.basename(relative);
  const statements = hasLibraryDocs ? proofModuleStatements(proofNavigation,relative) : [];
  const reverse = statements.length ? '<details class="statement-links"><summary>Statements proved in this module</summary><ul>'+
    statements.map(s=>'<li><a href="'+escape(s.href)+'">'+escape(s.label)+'</a></li>').join('')+'</ul></details>' : '';
  const body = `${breadcrumbs(relative, filename)}<h1>${escape(title)}</h1>
<nav class="source-actions" aria-label="Module links">${declarations}<a href="${escape(github)}">View on GitHub</a></nav>
${reverse}
${semanticControls(prefix,entry)}
<script defer src="${prefix}source-range.js"></script>
<pre class="source" tabindex="0" aria-label="Lean source"><code>${html}</code></pre>`;
  fs.writeFileSync(destination, shell(title, body, prefix, {math:false}).replace('<main>', '<main class="source-page">'));

}
fs.writeFileSync(path.join(out, '.nojekyll'), '');
console.log(`Built ${pages.size} pages and ${Object.keys(inventory).length} source views in docs/. No publishing performed.`);
