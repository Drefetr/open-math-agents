const neighborhoods = Array.from({length: 1 << 14}, (_, mask) => {
  const vertices = [];
  for (let i = 0; i < 14; i++) if (mask & (1 << i)) vertices.push(i);
  return vertices;
});
const count = Uint8Array.from(neighborhoods, vertices => vertices.length);
const ALL = (1 << 14) - 1;
const Y = 3;
const DS = 60;
const W = ALL ^ (Y | DS);
const bits = Array.from({length: 14}, (_, i) => 1 << i);
const doubleColumns = neighborhoods[DS].flatMap((i, a, ds) =>
  ds.slice(a + 1).map(j => bits[i] | bits[j]));
const adj = new Uint16Array(14);

function add(i, j) {
  adj[i] ^= bits[j];
  adj[j] ^= bits[i];
}

function terminalAtD(mark, paired, grade, high) {
  const old = adj[mark];
  const outside = ALL ^ (old | bits[mark]);
  const eligible = neighborhoods[outside].filter(j => !(adj[j] & old));
  for (let a = 0; a < eligible.length; a++) for (let b = a + 1; b < eligible.length; b++) {
    const i = eligible[a], j = eligible[b];
    if (adj[i] & bits[j]) continue;
    const support = old | bits[i] | bits[j];
    if (paired && !(support & Y)) continue;
    let sum = 0, deficit = 0;
    for (const u of neighborhoods[support]) {
      sum += grade[u];
      deficit += 8 - grade[u] + high[u];
    }
    if (sum < 56 || deficit > 10) continue;
    for (const u of neighborhoods[outside ^ bits[i] ^ bits[j]]) {
      const crossing = count[adj[u] & support];
      sum -= Math.max(0, crossing - 2);
      deficit += Math.max(0, 2 - crossing);
    }
    if (sum >= 56 && deficit <= 10) return true;
  }
  return false;
}

function secondY(degreeTenSix) {
  if (!(degreeTenSix & adj[1])) return false;
  const pool = neighborhoods[degreeTenSix];
  for (let a = 0; a < pool.length; a++) for (let b = a + 1; b < pool.length; b++) {
    for (let c = b + 1; c < pool.length; c++) for (let d = c + 1; d < pool.length; d++) {
      const selected = [pool[a], pool[b], pool[c], pool[d]];
      const support = selected.reduce((mask, v) => mask | bits[v], 1);
      if (!(support & adj[1]) || (adj[0] & support)) continue;
      if (selected.some(u => adj[u] & support)) continue;
      if (neighborhoods[ALL ^ (support | 2)].every(u => count[adj[u] & support] === 2)) return true;
    }
  }
  return false;
}

function inspect(paired, stats) {
  stats.graphs++;
  const high = Array.from(adj, mask => count[mask]);
  const grade = high.map((h, i) => i < 2 ? 9 : Math.min(10, 7 + h, (16 + h) >> 1));
  const fixed = paired ? DS : DS | bits[6];
  if (neighborhoods[W].some(i => grade[i] < Math.max(6, high[i]))) return;
  const potential = high.reduce((mask, h, i) => mask | (i >= 2 && h === 4 ? bits[i] : 0), 0);
  if (!paired && !secondY(potential)) return;
  stats.secondY++;
  if (!neighborhoods[fixed].every(i => terminalAtD(i, paired, grade, high))) return;
  stats.fixedPass++;
}

function realizeColumns(columns, paired, stats) {
  stats.cuts++;
  if (paired) add(0, 1);
  else {
    add(0, 2);
    add(1, 6);
  }
  columns.forEach((mask, i) => {
    for (const d of neighborhoods[mask]) add(d, i + 6);
  });
  const edges = [];
  for (let i = 6; i < 14; i++) for (let j = i + 1; j < 14; j++) {
    if (!(adj[i] & adj[j])) edges.push([i, j]);
  }
  function extend(edgeIndex) {
    if (edgeIndex === edges.length) {
      if (paired || count[adj[6]] === 4) inspect(paired, stats);
      return;
    }
    extend(edgeIndex + 1);
    const [i, j] = edges[edgeIndex];
    if ((adj[i] & adj[j]) || (!paired && i === 6 && count[adj[6]] === 4)) return;
    add(i, j);
    extend(edgeIndex + 1);
    add(i, j);
  }
  extend(0);
  adj.fill(0);
}

function cases(paired) {
  const stats = {cuts: 0, graphs: 0, secondY: 0, fixedPass: 0};
  const rem = [4, 4, 4, 4];
  if (!paired) rem[0]--;
  function fill(columns, at) {
    if (columns.length === 8) {
      if (rem.every(n => !n)) realizeColumns(columns, paired, stats);
      return;
    }
    for (let k = at; k < doubleColumns.length; k++) {
      const mask = doubleColumns[k];
      if (neighborhoods[mask].some(d => !rem[d - 2])) continue;
      for (const d of neighborhoods[mask]) rem[d - 2]--;
      columns.push(mask);
      fill(columns, k);
      columns.pop();
      for (const d of neighborhoods[mask]) rem[d - 2]++;
    }
  }
  if (paired) fill([], 0);
  else for (const first of neighborhoods[DS]) {
    rem[first - 2]--;
    fill([bits[first]], 0);
    rem[first - 2]++;
  }
  return stats;
}

const assert = require('node:assert/strict');
const paired = cases(true);
const unpaired = cases(false);
console.log(JSON.stringify({paired, unpaired}));
assert.deepEqual(paired, {cuts: 15, graphs: 203712, secondY: 203712, fixedPass: 0});
assert.deepEqual(unpaired, {cuts: 36, graphs: 102912, secondY: 864, fixedPass: 0});
