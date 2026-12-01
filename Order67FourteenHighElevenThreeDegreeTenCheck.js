const ALL = (1 << 14) - 1;
const bit = i => 1 << i;
const count = new Uint8Array(ALL + 1);
const ids = [[]];
for (let mask = 1; mask <= ALL; mask++) {
  const first = mask & -mask;
  count[mask] = count[mask ^ first] + 1;
  ids.push([31 - Math.clz32(first), ...ids[mask ^ first]]);
}
const D = 0;
const P = [1, 2];
const A = [3, 4, 5, 6];
const W = [7, 8, 9, 10, 11, 12, 13];
const selected = [...P, ...A];
const doubleColumns = selected.flatMap((i, k) => selected.slice(k + 1).map(j => [i, j]));
const grade = Int8Array.from([10, 10, 10, ...Array(11).fill(9)]);
const adj = new Uint16Array(14);
const residue = [];

function edge(i, j) {
  adj[i] ^= bit(j);
  adj[j] ^= bit(i);
}

function terminal(mark, support, n, oldLow, deficit) {
  const t = count[support];
  const floor = n === 10 ? 63 : 74;
  let raw = 5 * (n - t) - (oldLow + count[support & adj[mark]] - 2);
  let slack = 5 * n + 28 + t - oldLow - floor;
  for (const i of ids[support]) {
    raw += grade[i];
    slack -= deficit[i];
  }
  if (raw < floor || slack < 0) return false;
  for (const i of ids[ALL ^ (support | bit(mark))]) {
    const crossing = count[adj[i] & support];
    raw -= Math.max(0, crossing - 2);
    slack -= Math.max(0, 2 - crossing);
  }
  return raw >= floor && slack >= 0;
}

function grow(mark, required, extra, n, oldLow, deficit, predicate = null) {
  function search(support, remaining, k) {
    if (!k) return (!predicate || predicate(support)) && terminal(mark, support, n, oldLow, deficit);
    while (count[remaining] >= k) {
      const first = remaining & -remaining;
      const i = 31 - Math.clz32(first);
      remaining ^= first;
      if (!((support & adj[i])) && search(support | first, remaining, k - 1)) return true;
    }
    return false;
  }
  return search(required, ALL ^ (adj[mark] | bit(mark)), extra);
}

function probeP(mark, deficit) {
  const old = adj[mark];
  if (terminal(mark, old, 10, 5, deficit)) return true;
  const otherTen = 7 ^ bit(mark);
  if ((old & 1) && grow(mark, old, 1, 11, 4, deficit, s => (s & otherTen) === otherTen)) return true;
  if (grow(mark, old, 2, 11, 4, deficit)) return true;
  for (const drop of ids[old]) {
    const oldKept = old ^ bit(drop);
    const dAlreadyOld = oldKept & 1;
    // Every t=6 terminal needs both other degree-ten highs. If the pure D
    // would enter at a high swap, it must see the discarded anchor bare.
    if (!dAlreadyOld && !(adj[D] & bit(drop))) continue;
    if (grow(mark, oldKept, 2, 11, 5, deficit, s => (s & otherTen) === otherTen)) return true;
  }
  return false;
}

function inspect(stats) {
  stats.graphs++;
  const deficit = Array.from(adj, (mask, i) => 8 - grade[i] + count[mask]);
  if (!P.every(p => probeP(p, deficit))) return;
  stats.pPass++;
  if (!A.every(a => grow(a, adj[a], 2, 10, 6, deficit) || grow(a, adj[a], 4, 11, 5, deficit))) return;
  stats.apPass++;
  residue.push([...adj]);
}

function realize(columns, stats) {
  stats.cuts++;
  for (let j = 0; j < W.length; j++) for (const i of columns[j]) edge(W[j], i);
  const optional = W.flatMap((i, k) => W.slice(k + 1).filter(j => !(adj[i] & adj[j])).map(j => [i, j]));
  function complete(at) {
    if (at === optional.length) {
      inspect(stats);
      return;
    }
    complete(at + 1);
    const [i, j] = optional[at];
    if (adj[i] & adj[j]) return;
    edge(i, j);
    complete(at + 1);
    edge(i, j);
  }
  complete(0);
  for (let j = 0; j < W.length; j++) for (const i of columns[j]) edge(W[j], i);
}

const assert = require('node:assert/strict');
const counts = [];
for (let oldP = 0; oldP <= P.length; oldP++) {
  const stats = {oldP, cuts: 0, graphs: 0, pPass: 0, apPass: 0};
  for (const i of [...P.slice(0, oldP), ...A.slice(0, 4 - oldP)]) edge(D, i);
  const remaining = [0, 5, 5, 2, 2, 2, 2];
  for (const i of ids[adj[D]]) remaining[i]--;
  function cut(at, columns) {
    if (columns.length === W.length) {
      if (remaining.every(n => !n)) realize(columns, stats);
      return;
    }
    for (let k = at; k < doubleColumns.length; k++) {
      const [i, j] = doubleColumns[k];
      if (!remaining[i] || !remaining[j]) continue;
      remaining[i]--;
      remaining[j]--;
      columns.push(doubleColumns[k]);
      cut(k, columns);
      columns.pop();
      remaining[i]++;
      remaining[j]++;
    }
  }
  cut(0, []);
  console.log(JSON.stringify(stats));
  counts.push([stats.cuts, stats.graphs, stats.pPass, stats.apPass]);
  adj.fill(0);
}
assert.deepEqual(counts, [[21, 5241, 564, 6], [28, 7438, 996, 0], [56, 45911, 3874, 0]]);
const expectedShape = [4, 5, 5, ...Array(9).fill(2)];
for (const row of residue) {
  assert.deepEqual(row.slice(0, 12).map(mask => count[mask]), expectedShape);
  assert.equal(row[D], 120);
  assert.equal(row[1], 3968);
  assert.equal(row[2], 3968);
  assert.equal(count[row[12] & row[D]], 2);
  assert.equal(count[row[13] & row[D]], 2);
}
if (process.argv.includes('--dump')) {
  for (const row of residue) console.log(JSON.stringify(row));
}
