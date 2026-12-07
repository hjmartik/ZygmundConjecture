// SPDX-License-Identifier: Apache-2.0
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';

export const cards=JSON.parse(gunzipSync(fs.readFileSync(new URL('card-data.json.gz',import.meta.url))));
export function checkCardSource(bytes,expected) {
  if (createHash('sha256').update(bytes).digest('hex')!==expected)
    throw Error('Card annotations belong to different input bytes. Run collect-card-data.mjs.');
}
export function annotate(data,kind,ids) {
  const rows=kind==='tips'?data:data.strings;
  if (!ids || ids.length!==rows.length) throw Error('Card annotation count mismatch');
  const marks=ids.map(id=>cards.annotations[id]);
  if (kind==='goals') data.marks=marks;
  else rows.forEach((row,i)=>{if (marks[i].length) row.push(marks[i]);});
  return data;
}
