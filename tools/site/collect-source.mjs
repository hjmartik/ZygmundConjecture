// Run with lake env after building the library and its example modules.
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [program, directory, revision] = process.argv.slice(2);
if (process.argv.length !== 5 || !/^[a-f0-9]{40}$/.test(revision)) {
  throw Error('Usage: lake env node ../tools/site/collect-source.mjs VERSO_LITERATE FRESH_WORK_DIRECTORY PUBLIC_COMMIT');
}
const exe = fs.realpathSync(program);
const work = path.resolve(directory);
const library = path.join(root, 'lean');
const comparator = path.join(work, 'comparator');
const objects = path.join(library, '.lake/build/lib/lean');
const inventory = JSON.parse(fs.readFileSync(path.join(root, 'verification/SOURCE-MANIFEST.json'))).sha256;
fs.mkdirSync(work);
fs.mkdirSync(comparator);
for (const [file, digest] of Object.entries(inventory)) {
  const bytes = fs.readFileSync(path.join(root, file));
  if (createHash('sha256').update(bytes).digest('hex') !== digest) {
    throw Error('Source differs from release: ' + file);
  }
  if (!file.startsWith('lean/')) fs.writeFileSync(path.join(comparator, path.basename(file)), bytes);
}

// Lake may report paths relative to its caller. The tools run in the fresh directory.
const absoluteEntries = value => (value ?? '').split(path.delimiter).filter(Boolean).map(p => path.resolve(p));
const env = {
  ...process.env,
  LEAN_SRC_PATH: [library, comparator, ...absoluteEntries(process.env.LEAN_SRC_PATH)].join(path.delimiter),
  LEAN_PATH: [objects, ...absoluteEntries(process.env.LEAN_PATH)].join(path.delimiter),
};
const options = {env, cwd: work, stdio: 'inherit'};
for (const file of Object.keys(inventory)) {
  const projectModule = file.startsWith('lean/');
  const module = (projectModule ? file.slice(5, -5) : path.basename(file, '.lean')).replaceAll('/', '.');
  console.log(module);
  if (!projectModule) {
    // The included Inspect module writes its diagnostic output in the working directory.
    execFileSync('lean', ['--root=' + comparator, '-i', path.join(comparator, module + '.ilean'),
      path.join(comparator, module + '.lean')], options);
  }
  const args = [module, path.join(work, module + '.json')];
  if (projectModule) args.push('-DautoImplicit=false');
  execFileSync(exe, args, options);
}
const sysroot = execFileSync('lean',['--print-prefix'],{encoding:'utf8',env}).trim();
const mathlib = absoluteEntries(env.LEAN_PATH).map(p=>path.resolve(p,'../../../..')).find(p=>fs.existsSync(path.join(p,'Mathlib.lean')));
if (!mathlib) throw Error('Cannot locate Mathlib sources on the Lake environment path');
for (const [program,...args] of [
  ['collect-upstream.mjs',objects,comparator,mathlib,sysroot],
  ['collect-api-tips.mjs',work],
  ['notation-index.mjs',work,path.join(root,'tools/site/notation-index.json.gz')],
  ['collect-navigation.mjs',objects,comparator,path.join(root,'tools/site/source-navigation.json.gz')],
  ['proof-declarations.mjs',objects,path.join(root,'tools/site/proof-declarations.json.gz')],
]) execFileSync(process.execPath,[path.join(root,'tools/site',program),...args],options);
execFileSync(process.execPath, [path.join(root, 'tools/site/index-source.mjs'), objects, work, revision,
  path.join(root, 'tools/site/source-index.json.gz')], {stdio: 'inherit'});

execFileSync(process.execPath,[path.join(root,'tools/site/collect-card-data.mjs'),objects,comparator,work,
  path.join(root,'tools/site/card-data.json.gz'),mathlib,sysroot],options);
