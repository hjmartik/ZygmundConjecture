// SPDX-License-Identifier: Apache-2.0
// Keep doc-gen4's original inputs for the next offline build. Pages request
// immutable siblings whose digest includes the resolved names of dependencies.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';

const version = /\.asset-[0-9a-f]{20}(?=\.[\w]+$)/;
function resources(html, change) {
  return html.replace(/<(?:script|link|iframe)\b[^>]*>/gi, tag =>
    tag.replace(/\b(src|href)="([^"#?]+)"/g, (attr, key, url) => {
      if (/^(?:\/|[a-z]+:)/i.test(url)) return attr;
      return key+'="'+change(url)+'"';
    }));
}

// API HTML is both an input and an output of the generator.
export const canonicalResources = html => resources(html, url => url.replace(version,''));

export function publishSharedAssets(out) {
  const names = new Set();
  const old = [];
  for (const dir of ['', 'api', 'api/find', 'api/declarations']) {
    const base = path.join(out,dir);
    if (!fs.existsSync(base)) continue;
    for (const file of fs.readdirSync(base)) {
      const name = path.posix.join(dir,file);
      if (version.test(file)) old.push(name);
      else if (name === 'api/navbar.html' || /\.(?:css|js|svg|bmp|json)$/.test(file)) names.add(name);
    }
  }
  const published = new Map();
  const visiting = new Set();
  function pageResources(html,dir) {
    return resources(html,url => {
      const target = path.posix.join(dir,url.replace(version,''));
      if (!names.has(target)) return url;
      return url.slice(0,url.lastIndexOf('/')+1)+path.posix.basename(publish(target));
    });
  }
  function publish(name) {
    if (published.has(name)) return published.get(name);
    if (visiting.has(name)) throw Error('Circular shared asset dependency: '+name);
    visiting.add(name);
    let bytes = fs.readFileSync(path.join(out,name));
    if (name === 'api/navbar.html') bytes = Buffer.from(pageResources(bytes.toString(),'api'));
    if (name.endsWith('.js')) {
      const js = bytes.toString().replace(/(["'`])(\$\{SITE_ROOT\})?((?:[.\w/-]+)\.(?:js|json|bmp))\1/g,
        (whole, quote, siteRoot, url) => {
          const target = path.posix.join(siteRoot ? 'api' : path.posix.dirname(name),url);
          if (!names.has(target)) return whole;
          const dest = publish(target);
          return quote+(siteRoot ?? '')+url.slice(0,url.lastIndexOf('/')+1)+path.posix.basename(dest)+quote;
        });
      if (name.startsWith('api/') && js !== bytes.toString()) {
        bytes = Buffer.from('// Local dependency URLs fingerprinted by the site generator.\n'+js);
      } else {
        bytes = Buffer.from(js);
      }
    }
    const hash = createHash('sha256').update(bytes).digest('hex').slice(0,20);
    const dest = name.replace(/(\.[^.]+)$/,'.asset-'+hash+'$1');
    fs.writeFileSync(path.join(out,dest),bytes);
    visiting.delete(name);
    published.set(name,dest);
    return dest;
  }
  function updatePages(dir) {
    for (const entry of fs.readdirSync(path.join(out,dir),{withFileTypes:true})) {
      const rel = path.posix.join(dir,entry.name);
      if (entry.isDirectory()) {
        if (!['vendor','files','source-navigation'].includes(rel)) updatePages(rel);
      } else if (entry.name.endsWith('.html') && !version.test(entry.name)) {
        const file = path.join(out,rel);
        const before = fs.readFileSync(file,'utf8');
        const html = pageResources(before,dir);
        if (html !== before) fs.writeFileSync(file,html);
      }
    }
  }
  updatePages('');
  const keep = new Set(published.values());
  for (const name of old) if (!keep.has(name)) fs.unlinkSync(path.join(out,name));
}
