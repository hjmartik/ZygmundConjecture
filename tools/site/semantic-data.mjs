// Produce small, independently loadable slices of the pinned Verso output.
import { gzipSync } from 'node:zlib';

export function semanticChunk(line) {
  return Math.floor((line - 1) / 64);
}

function table() {
  const ids = new Map();
  const values = [];
  return {
    values,
    add(value) {
      const key = typeof value === 'string' ? value : JSON.stringify(value);
      if (!ids.has(key)) {
        ids.set(key, values.length);
        values.push(value);
      }
      return ids.get(key);
    }
  };
}

export function semanticData(source, verso) {
  const bytes = Buffer.from(source);
  const lineStarts = [0];
  for (let i = 0; i < bytes.length; i++) if (bytes[i] === 10) lineStarts.push(i + 1);

  const chunks = new Map();
  const linesWithSteps = new Set();
  const seenSteps = new Set();
  const plainCode = new Map();
  const goalText = new Map();
  const counts = {tips: 0, typed: 0, documented: 0, steps: 0, completed: 0};

  function chunkFor(line) {
    const id = semanticChunk(line);
    if (!chunks.has(id)) chunks.set(id, {id, tips: table(), strings: table(), goals: table(), steps: []});
    return chunks.get(id);
  }

  function plain(key) {
    if (plainCode.has(key)) return plainCode.get(key);
    const node = verso.code[key];
    let value;
    if (node.token) value = verso.tokens[node.token.tok].content;
    else if (node.seq) value = node.seq.highlights.map(plain).join('');
    else if (node.text || node.unparsed) value = (node.text ?? node.unparsed).str;
    else if (node.span || node.tactics) value = plain((node.span ?? node.tactics).content);
    else if (node.point) value = '';
    else throw Error('Unknown Verso goal fragment at ' + key);
    plainCode.set(key, value);
    return value;
  }

  function readGoal(key) {
    if (!goalText.has(key)) {
      const goal = verso.goals[key];
      const hypotheses = goal.hypotheses.map(h => {
        const names = h.names.map(k => verso.tokens[k].content).join(' ');
        return names + ' : ' + plain(h.typeAndVal);
      });
      goalText.set(key, [goal.name || '', (goal.goalPrefix ?? '⊢ ') + plain(goal.conclusion), hypotheses]);
    }
    return goalText.get(key);
  }

  function addStep({startPos, endPos, info}) {
    if (endPos <= startPos || endPos > bytes.length) throw Error('Verso tactic outside source at ' + startPos);
    const identity = [startPos, endPos, ...info].join(',');
    if (seenSteps.has(identity)) return;
    seenSteps.add(identity);
    let lo = 0;
    let hi = lineStarts.length;
    while (lo + 1 < hi) {
      const mid = (lo + hi) >>> 1;
      if (lineStarts[mid] <= startPos) lo = mid;
      else hi = mid;
    }
    const line = lo + 1;
    const column = [...bytes.toString('utf8', lineStarts[lo], startPos)].length + 1;
    const firstLineEnd = Math.min(endPos, (lineStarts[lo + 1] ?? bytes.length + 1) - 1);
    const firstLine = [...bytes.toString('utf8', startPos, firstLineEnd).trimEnd()];
    if (!firstLine.length) return;
    const label = firstLine.slice(0, 96).join('') + (endPos > firstLineEnd || firstLine.length > 96 ? '…' : '');
    const chunk = chunkFor(line);
    const goals = info.map(key => {
      const [name, conclusion, hypotheses] = readGoal(key);
      return chunk.goals.add([name, chunk.strings.add(conclusion), hypotheses.map(h => chunk.strings.add(h))]);
    });
    chunk.steps.push([line, column, label, goals]);
    linesWithSteps.add(line);
    counts.steps++;
    if (!info.length) counts.completed++;
  }

  function addTip(line, token) {
    const kind = token.kind;
    if (!kind || typeof kind !== 'object') return;
    const data = Object.values(kind)[0];
    const type = data.signature || data.type || '';
    const docs = data.docs || data['doc?'] || '';
    if (!type && !docs) return;
    const signature = data.signature || (type ? token.content + ' : ' + type : token.content);
    const chunk = chunkFor(line);
    const id = chunk.tips.add([signature, docs]);
    counts.tips++;
    if (type) counts.typed++;
    if (docs) counts.documented++;
    return chunk.id + '.' + id;
  }

  function finish() {
    const packed = [];
    for (const chunk of [...chunks.values()].sort((a, b) => a.id - b.id)) {
      function pack(kind, value) {
        const data = gzipSync(JSON.stringify(value), {level: 6}).toString('base64');
        packed.push([chunk.id, kind, data]);
      }
      if (chunk.tips.values.length) pack('tips', chunk.tips.values);
      if (chunk.steps.length) {
        // Stable order also distinguishes nested tactics beginning on the same line.
        chunk.steps.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2].length - b[2].length);
        pack('goals', {steps: chunk.steps, goals: chunk.goals.values, strings: chunk.strings.values});
      }
    }
    return {packed, stepLines: [...linesWithSteps].sort((a,b) => a-b), counts};
  }
  return {addTip, addStep, finish};
}
