import {annotate} from './card-data.mjs';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import fs from 'node:fs';
import path from 'node:path';

export function writeSemanticAssets(out) {
  for (const file of ['semantic-reader.js', 'semantic-reader.css', 'reader-doc.js']) {
    fs.copyFileSync(new URL(file, import.meta.url), path.join(out, file));
  }
}

// Bind the lazy requests to the actual uncompressed data shipped with this page.
export function writeReadingData(destination, chunks, annotations) {
  const digest = createHash('sha256');
  for (const [i,[chunk,kind,packed]] of chunks.entries()) {
    const raw=JSON.parse(gunzipSync(Buffer.from(packed,'base64')));
    const data=Buffer.from(JSON.stringify(annotate(raw,kind,annotations[i])));
    const suffix = '.'+chunk+'.'+kind+'.json';
    fs.writeFileSync(destination+suffix,data);
    digest.update(suffix+':'+data.length+':').update(data);
  }
  return digest.digest('hex').slice(0,20);
}

export function semanticControls(prefix, entry, version) {
  if (!entry.semantic.length) return '';
  const hasTips = entry.semantic.some(([,kind]) => kind === 'tips');
  const hasGoals = entry.stepLines.length > 0;
  return `<link rel="stylesheet" href="${prefix}semantic-reader.css">
<script defer src="${prefix}reader-doc.js"></script>
<script defer src="${prefix}semantic-reader.js"></script>
<div class="lean-reader-tools" data-reading-version="${version}" hidden>
${hasTips ? '<button type="button" id="lean-inspect" aria-pressed="false">Inspect names</button><span id="lean-instructions">Hover over a name for its type, or use Inspect names. Project name cards also offer Find references.</span>' : ''}
${hasGoals ? '<span class="lean-step-key">Select a diamond beside a line to see its proof state.</span>' : ''}
</div>
<div id="lean-tip" role="tooltip" hidden></div>
<section id="lean-goals" class="lean-panel" role="region" tabindex="-1" aria-labelledby="lean-panel-title" hidden>
<div class="lean-panel-heading"><h2 id="lean-panel-title"></h2><button type="button" id="lean-close">Close</button></div>
<div id="lean-panel-body" aria-live="polite"></div></section>`;
}
