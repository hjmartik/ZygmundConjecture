import fs from 'node:fs';
import path from 'node:path';

export function writeSemanticAssets(out) {
  for (const file of ['semantic-reader.js', 'semantic-reader.css', 'reader-doc.js']) {
    fs.copyFileSync(new URL(file, import.meta.url), path.join(out, file));
  }
}

export function semanticControls(prefix, entry) {
  if (!entry.semantic.length) return '';
  const hasTips = entry.semantic.some(([,kind]) => kind === 'tips');
  const hasGoals = entry.stepLines.length > 0;
  return `<link rel="stylesheet" href="${prefix}semantic-reader.css">
<script defer src="${prefix}reader-doc.js"></script>
<script defer src="${prefix}semantic-reader.js"></script>
<div class="lean-reader-tools" hidden>
${hasTips ? '<button type="button" id="lean-inspect" aria-pressed="false">Inspect names</button><span id="lean-instructions">Hover over a name for its type. Turn on Inspect names to select one by touch or keyboard.</span>' : ''}
${hasGoals ? '<span class="lean-step-key">Select a diamond beside a line to see its proof state.</span>' : ''}
</div>
<div id="lean-tip" role="tooltip" hidden></div>
<section id="lean-goals" class="lean-panel" role="region" tabindex="-1" aria-labelledby="lean-panel-title" hidden>
<div class="lean-panel-heading"><h2 id="lean-panel-title"></h2><button type="button" id="lean-close">Close</button></div>
<div id="lean-panel-body" aria-live="polite"></div></section>`;
}
