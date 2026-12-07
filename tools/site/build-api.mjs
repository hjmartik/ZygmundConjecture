// Generate documentation for the published independent specification. SPDX-License-Identifier: Apache-2.0
import fs from 'node:fs';
import path from 'node:path';
import {formatApi} from './format-api.mjs';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const [program, directory, revision] = process.argv.slice(2);
if (process.argv.length !== 5 || !/^[0-9a-f]{40}$/.test(revision ?? '')) {
  throw Error('Usage: node tools/site/build-api.mjs DOC_GEN4 FRESH_BUILD_DIRECTORY PUBLIC_GIT_COMMIT');
}
const exe = fs.realpathSync(program);
const build = path.resolve(directory);
const inventory = JSON.parse(fs.readFileSync(path.join(root, 'verification/inputs/SNAPSHOT.json'))).specification_sources;
const github = 'https://github.com/hjmartik/ZygmundConjecture/blob/' + revision + '/lean/';
const modules = Object.entries(inventory).sort(([a], [b]) => a.localeCompare(b, 'en'));
const run = (...args) => execFileSync(exe, args, { cwd: path.join(root, 'lean'), stdio: 'inherit' });

for (const [name, digest] of modules) {
  const file = name.replaceAll('.', '/') + '.lean';
  const bytes = fs.readFileSync(path.join(root, 'lean', file));
  if (createHash('sha256').update(bytes).digest('hex') !== digest) throw Error('Source differs from release: ' + file);
}
fs.mkdirSync(build);
run('bibPrepass', '--none', '--build', build);
for (const [name] of modules) {
  console.log(name);
  run('single', '--build', build, name, 'api-docs.db', github + name.replaceAll('.', '/') + '.lean');
}
run('fromDb', '--build', build, path.join(build, 'api-docs.db'));
run('headerData', '--build', build);

const doc = path.join(build,'doc');
formatApi(doc,github,inventory,exe);
console.log('API pages in',doc);
