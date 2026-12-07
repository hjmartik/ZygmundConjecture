// Read finite-sum macro expansions from Verso, or collect them with the pinned Lean frontend.
import fs from 'node:fs';
import path from 'node:path';
import {execFile} from 'node:child_process';
import {promisify} from 'node:util';
import {gzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {notationLinks} from './notation-links.mjs';
const run = promisify(execFile);
const root = fileURLToPath(new URL('../../',import.meta.url));

export function notationInputs(root) {
  const inventory = JSON.parse(fs.readFileSync(path.join(root,'verification/SOURCE-MANIFEST.json'),'utf8')).sha256;
  const inputs = [];
  for (const file of Object.keys(inventory).sort()) {
    const source = fs.readFileSync(path.join(root,file),'utf8');
    const sha256 = createHash('sha256').update(source).digest('hex');
    if (sha256 !== inventory[file]) throw Error('Source differs from release: ' + file);
    if (!source.includes('∑')) continue;
    const module = (file.startsWith('lean/') ? file.slice(5,-5) : path.basename(file,'.lean')).replaceAll('/','.');
    inputs.push({file, module, source, sha256});
  }
  return inputs;
}

export function writeNotationIndex(inputs, rangesByModule, output) {
  const files = {};
  let total = 0;
  for (const {file, module, source, sha256} of inputs) {
    const raw = rangesByModule.get(module);
    if (!Array.isArray(raw)) throw Error('Missing notation observation for ' + module);
    // Repeated visits to a macro (e.g. in elaborated tactics) describe one source token.
    const sorted = raw.toSorted(([a,b],[c,d]) => a-c || b-d);
    const ranges = sorted.filter(([a,b],i) => !i || sorted[i-1][0] !== a || sorted[i-1][1] !== b);
    const record = {sha256, ranges};
    notationLinks(source,record);
    files[file] = record;
    total += ranges.length;
  }
  const data = gzipSync(JSON.stringify({version:1, files}),{level:9});
  const pending = output + '.tmp';
  fs.writeFileSync(pending,data);
  fs.renameSync(pending,output);
  console.log(total + ' finite-sum symbols from ' + inputs.length + ' source files');
}

async function main() {
  const [directory, output, parallelism = '2'] = process.argv.slice(2);
  const jobs = Number(parallelism);
  if (!directory || !output || process.argv.length > 5 || !Number.isSafeInteger(jobs) || jobs < 1) {
    throw Error('Usage: lake env node ../tools/site/notation-index.mjs VERSO_WORK OUTPUT.gz [JOBS]');
  }
  const work = path.resolve(directory);
  const observationDir = fs.mkdtempSync(path.join(work,'notation-'));
  const inputs = notationInputs(root), ranges = new Map();
  let next = 0;
  async function worker() {
    while (next < inputs.length) {
      const item = inputs[next++];
      const verso = JSON.parse(fs.readFileSync(path.join(work,item.module+'.json'),'utf8'));
      if (verso.module !== item.module) throw Error('Unexpected Verso module: ' + item.module);
      if (Object.hasOwn(verso,'sumNotation')) {
        if (verso.sumNotation?.source !== item.source) throw Error('Stale Verso notation: ' + item.module);
        ranges.set(item.module,verso.sumNotation.ranges);
        continue;
      }
      const file = path.join(observationDir,item.module+'.json');
      // The comparator tools may write diagnostics in the current directory.
      // Use a disposable directory and preserve the absolute project search paths.
      const search = (process.env.LEAN_PATH ?? '').split(path.delimiter).filter(Boolean).map(p=>path.resolve(p));
      const env = {...process.env, LEAN_PATH:[path.join(work,'comparator'), ...search].join(path.delimiter)};
      await run('lean',['--run',path.join(root,'tools/site/notation-collect.lean'),
        path.join(root,item.file),item.module,file],{cwd:observationDir,env,maxBuffer:16*1024*1024});
      ranges.set(item.module,JSON.parse(fs.readFileSync(file,'utf8')));
    }
  }
  await Promise.all(Array.from({length:Math.min(jobs,inputs.length)},worker));
  writeNotationIndex(inputs,ranges,path.resolve(output));
}
if (process.argv[1] && pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url) await main();
