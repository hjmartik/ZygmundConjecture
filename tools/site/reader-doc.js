// Render common inline notation in declaration cards. Keep Lean code and all
// other docstring text literal, including angle brackets in inequalities.
window.leanDeclarationContents = function (signature, doc) {
  const pre = document.createElement('pre');
  pre.textContent = signature;
  if (!doc) return [pre];
  const paragraph = document.createElement('p');
  paragraph.className = 'lean-doc';
  const inline = /`([^`\n]+)`|\bL\^([a-zA-Z0-9]+)\b/gu;
  let end = 0;
  for (const match of doc.matchAll(inline)) {
    paragraph.append(doc.slice(end,match.index));
    if (match[1] !== undefined) {
      const code = document.createElement('code');
      code.textContent = match[1];
      paragraph.append(code);
    } else {
      const power = document.createElement('sup');
      power.textContent = match[2];
      paragraph.append('L',power);
    }
    end = match.index + match[0].length;
  }
  paragraph.append(doc.slice(end));
  return [paragraph,pre];
};
