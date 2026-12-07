// Lean's macro-expansion info records byte ranges; source-browser offsets use UTF-16.
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
const target = {m:'Mathlib.Algebra.BigOperators.Group.Finset.Defs',n:'Finset.sum'};

export function readNotationIndex(file = new URL('notation-index.json.gz',import.meta.url)) {
  const index = JSON.parse(gunzipSync(fs.readFileSync(file)));
  if (index.version !== 1) throw Error('Unexpected notation index format');
  return index.files;
}

export function notationLinks(source,record) {
  if (!record) return [];
  const bytes = Buffer.from(source);
  if (createHash('sha256').update(bytes).digest('hex') !== record.sha256) throw Error('Stale notation index');
  let endByte = 0, endOffset = 0;
  return record.ranges.map(([start,end]) => {
    if (!Number.isSafeInteger(start) || !Number.isSafeInteger(end) || start < endByte || end !== start+3 ||
        end > bytes.length || bytes.toString('utf8',start,end) !== '∑') throw Error('Invalid Lean sum range');
    const offset = endOffset + bytes.toString('utf8',endByte,start).length;
    endByte = end;
    endOffset = offset+1;
    return [offset,endOffset,target];
  });
}
