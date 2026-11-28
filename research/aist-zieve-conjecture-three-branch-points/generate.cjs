// Generate transitive permutation triples for the target CSV.
// Run with Node.js: node generate.cjs ../search/all33-36.csv witnesses.tsv
// a swaps consecutive pairs on the first d-fix2 labels and fixes the rest.
// The last column stores the one-line permutation b as base64-encoded bytes.
// Composition acts right to left. The third permutation is (a b)^(-1).
'use strict';
const fs = require('node:fs');
const [input, output] = process.argv.slice(2);
if (!input || !output) throw new Error('Expected an input CSV and an output TSV.');

const groups = new Map();
const lines = fs.readFileSync(input, 'utf8').trim().split(/\r?\n/);
const header = lines.shift().split(',');
const columns = ['d', 'fix2', 'fix3', 'third_partition'].map(name => header.indexOf(name));
if (columns.includes(-1)) throw new Error('CSV is missing a required passport column.');
for (const line of lines) {
  const cells = line.split(',');
  const [degree, fixed2, fixed3, partition] = columns.map(column => cells[column]);
  const group = [degree, fixed2, fixed3].join(',');
  if (!groups.has(group)) groups.set(group, []);
  groups.get(group).push(partition.split(' ').map(Number).sort((x, y) => x - y));
}

// Positive parts are the digits in base d+1. All target keys are exact
// JavaScript integers. The first digit is nonzero, so the length is recoverable.
function pack(parts, base) {
  let key = 0;
  for (const n of parts) key = key * base + n;
  return key;
}

function findGroup(d, fixed2, fixed3, targets) {
  const needed = new Map(targets.map(p => [pack(p, d + 1), p]));
  if (needed.size !== targets.length) throw new Error('Duplicate passport or packed key.');
  const maxLength = Math.max(...targets.map(p => p.length));
  if (!Number.isSafeInteger((d + 1) ** maxLength)) throw new Error('Packed key too long.');
  const a = Uint8Array.from({length:d}, (_, i) => i < d - fixed2 ? i ^ 1 : i);
  const b = new Uint8Array(d);
  const labels = Uint8Array.from({length:d}, (_, i) => i);
  const seen = new Uint8Array(d);
  const queue = new Uint8Array(d);
  const lengths = new Uint8Array(maxLength);
  let state = (0x7934dd1f ^ (d << 16) ^ (fixed2 << 8) ^ fixed3) >>> 0;
  function random() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>> 0;
  }
  const rows = [];
  let trials = 0;
  while (needed.size) {
    trials++;
    for (let i = d - 1; i > 0; i--) {
      const j = random() % (i + 1);
      const temp = labels[i];
      labels[i] = labels[j];
      labels[j] = temp;
    }
    for (let i = 0; i < d - fixed3; i += 3) {
      b[labels[i]] = labels[i + 1];
      b[labels[i + 1]] = labels[i + 2];
      b[labels[i + 2]] = labels[i];
    }
    for (let i = d - fixed3; i < d; i++) b[labels[i]] = labels[i];
    seen.fill(0);
    let count = 0;
    for (let i = 0; i < d; i++) {
      if (seen[i]) continue;
      count++;
      if (count > maxLength) break;
      let point = i, length = 0;
      do {
        seen[point] = 1;
        point = a[b[point]];
        length++;
      } while (point !== i);
      let pos = count - 1;
      while (pos > 0 && lengths[pos - 1] > length) {
        lengths[pos] = lengths[pos - 1];
        pos--;
      }
      lengths[pos] = length;
    }
    if (count > maxLength) continue;
    let key = 0;
    for (let i = 0; i < count; i++) key = key * (d + 1) + lengths[i];
    const parts = needed.get(key);
    if (!parts) continue;
    seen.fill(0);
    queue[0] = 0;
    seen[0] = 1;
    let tail = 1;
    for (let head = 0; head < tail; head++) {
      const point = queue[head];
      for (const next of [a[point], b[point]]) {
        if (seen[next]) continue;
        seen[next] = 1;
        queue[tail++] = next;
      }
    }
    if (tail !== d) continue;
    rows.push([d, fixed2, fixed3, parts.join(' '), Buffer.from(b).toString('base64')].join('\t'));
    needed.delete(key);
  }
  console.log('degree', d, 'fix2', fixed2, 'fix3', fixed3, 'witnesses', rows.length, 'trials', trials);
  return rows.sort();
}

const rows = ['d\tfix2\tfix3\tthird\tb_base64'];
for (const [group, targets] of groups) {
  rows.push(...findGroup(...group.split(',').map(Number), targets));
}
fs.writeFileSync(output, rows.join('\n') + '\n');
console.log('total', rows.length - 1);
