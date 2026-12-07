// SPDX-License-Identifier: Apache-2.0
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';

const digest = data => createHash('sha256').update(data).digest('hex');
// Only classify names in explicit open lists. In particular, a proof on
// the same line as a scoped "open … in" can contain ordinary uses.
function openedNames(source) {
  const lists = new Map();
  const command = /^[ \t]*open[ \t]+[\p{L}\p{N}\p{M}_.']+\s*\(([\p{L}\p{N}\p{M}_.'\s]+)\)[ \t]*(?:in\b[ \t]*)?(?:--[^\n]*)?$/dgmu;
  let cursor = 0, line = 1;
  for (const match of source.matchAll(command)) {
    const start = match.indices[1][0];
    for (; cursor < start; cursor++) if (source[cursor] === '\n') line++;
    for (const [i, text] of match[1].split('\n').entries()) {
      const names = text.trim().split(/\s+/u).filter(Boolean);
      if (names.length) lists.set(line+i,new Set(names));
    }
  }
  return lists;
}
export function prepareNavigation(output, manifest, navigation) {
  const index = JSON.parse(gunzipSync(fs.readFileSync(new URL('source-navigation.json.gz', import.meta.url))));
  if (index.manifest !== digest(manifest)) throw Error('Regenerate the Lean source navigation index');
  const dir = path.join(output, 'source-navigation');
  fs.mkdirSync(dir, {recursive:true});
  function store(stem, ext, bytes) {
    const name = stem + '-' + digest(bytes).slice(0,20) + '.' + ext;
    fs.writeFileSync(path.join(dir,name),bytes);
    return name;
  }
  const openLists = index.files.map(file =>
    openedNames(fs.readFileSync(path.resolve(output,'..',file),'utf8')));
  // Resolve reading links against both the full Lean name and its defining file.
  const reading = {};
  for (const [id,[name,file,line,,priv]] of index.declarations.entries()) {
    const loc = navigation?.locations.get(name);
    if (priv || !loc || navigation.ambiguous.has(name) || loc.file !== index.files[file] || loc.line !== line) continue;
    const doc = loc.kind === 'spec' && navigation.apiData[name];
    const guides = navigation.guideLinks.get(name);
    if (doc || guides) reading[id] = {
      ...(doc && !doc.sourceProof ? {reference:'api/'+doc.docLink.replace(/^\.\//,'')} : {}),
      ...(guides ? {guides:guides.map(({name,href})=>[name,href])} : {})
    };
  }
  const readingAsset = store('reading','json',JSON.stringify(reading));
  const shards = [];
  const pageSize = 128;
  for (let id = 0; id < index.uses.length; id += pageSize) {
    const rows = index.uses.slice(id,id+pageSize).map((uses,offset) => {
      const name = index.declarations[id+offset][0];
      return uses.map(([file,line,owners]) => {
        const row = [file,line,index.snippets[file][line]];
        const opened = openLists[file].get(line);
        if (opened && [...opened].some(token=>name===token || name.endsWith('.'+token))) row.push('open');
        const writtenUp = owners?.filter(owner => reading[owner]?.guides);
        if (writtenUp?.length) {
          if (row.length === 3) row.push(null);
          row.push(writtenUp);
        }
        return row;
      });
    });
    shards.push(store('references','json',JSON.stringify(rows)));
  }
  const catalog = store('names','json',JSON.stringify({
    files:index.files, names:index.declarations, pageSize, shards
  }));
  const assets = Object.fromEntries(['js','css'].map(ext =>
    [ext,store('navigation',ext,fs.readFileSync(new URL('source-navigation.'+ext,import.meta.url)))]));
  const fileIndices = new Map(index.files.map((file,i)=>[file,i]));
  const spans = file => index.spans[fileIndices.get(file)];
  function controls(prefix, location) {
    const base = prefix+'source-navigation/';
    return `<div class="source-navigation" data-location="${location}" data-catalog="${base+catalog}" data-reading="${base+readingAsset}">
<link rel="stylesheet" href="${base+assets.css}"><script defer src="${base+assets.js}"></script>
<button class="source-open" type="button" hidden>Go to name or file…</button>
<dialog aria-labelledby="source-search-title"><div class="source-dialog-heading"><h2 id="source-search-title">Go to name or file</h2><button type="button" class="source-close" aria-label="Close dialog">Close</button></div>
<label class="source-query">Name or file<input type="search" autocomplete="off" spellcheck="false" placeholder="Declaration, module or file name"></label>
<p class="source-status" role="status"></p><ul class="source-matches"></ul>
<button class="source-more" type="button" hidden>Show more</button></dialog></div>`;
  }
  // Remove superseded assets only after all pages have been written successfully.
  function finish() {
    const current = new Set([catalog, readingAsset, ...shards, ...Object.values(assets)]);
    for (const name of fs.readdirSync(dir)) {
      if (/^(?:names|reading|references|navigation)-[a-f0-9]{20}\.(?:js|css|json)$/.test(name) && !current.has(name))
        fs.unlinkSync(path.join(dir,name));
    }
  }
  return {controls,spans,finish};
}
