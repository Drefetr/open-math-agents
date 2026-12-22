// Fourteen highs, ordinary independence ten, six P, and both V at distinct P.
// Exact P skeleton and cross cut. The remaining six internal highs are relaxed.
const all = (1 << 14) - 1;
const pMask = (1 << 6) - 1;
const outsideStart = 8;
const counts = new Uint8Array(all + 1);
const lists = [[]];
for (let mask = 1; mask <= all; mask++) {
  const bit = mask & -mask;
  counts[mask] = counts[mask ^ bit] + 1;
  lists.push([31 - Math.clz32(bit), ...lists[mask ^ bit]]);
}
const bits = mask => lists[mask];
const pop = mask => counts[mask];
const stats = {pGraphs: 0, crossingCuts: 0, starCuts: 0};
const rows = [];
const dump = process.argv.includes('--dump');

function permutations(items) {
  if (!items.length) return [[]];
  return items.flatMap((item, index) => permutations(items.filter((_, j) => j !== index))
    .map(end => [item, ...end]));
}
const maps = [[0, 1], [1, 0]].flatMap(centers => permutations([2, 3, 4, 5]).map(leaves => {
  const permutation = [...centers, ...leaves];
  const remap = Array.from({length: 64}, (_, mask) => bits(mask).reduce((m, i) => m | 1 << permutation[i], 0));
  return {permutation, remap};
}));

function compare(x, y) {
  for (let i = 0; i < x.length; i++) if (x[i] !== y[i]) return x[i] - y[i];
  return 0;
}

function fits(adj, possible, b, c, mark, support) {
  const selected = bits(support);
  const B = 25 + selected.reduce((sum, i) => sum + b[i], 0);
  let excess = 8;
  let loss = selected.reduce((sum, i) => sum + 7-c[i], 0);
  for (const i of bits(all ^ (support | 1 << mark))) {
    excess += Math.max(0, pop(adj[i] & support)-2);
    loss += Math.max(0, 2-pop(possible[i] & support));
  }
  return B-excess >= 63 && loss <= 10;
}

function completeColumns(highP, columns) {
  stats.crossingCuts++;
  const adj = [...highP, 1, 2, ...columns];
  adj[0] |= 1 << 6;
  adj[1] |= 1 << 7;
  for (let j = 0; j < columns.length; j++) {
    for (const p of bits(columns[j])) adj[p] |= 1 << (outsideStart+j);
  }
  const possible = [...adj];
  for (let i = outsideStart; i < 14; i++) for (let j = i+1; j < 14; j++) {
    if (adj[i] & adj[j]) continue;
    possible[i] |= 1 << j;
    possible[j] |= 1 << i;
  }
  const b = possible.map((mask, i) => i < 6 ? 10 : i < 8 ? 8 : Math.min(9, 6+pop(mask)));
  const c = b.map((v, i) => i < 6 ? 5 : i < 8 ? 7 : Math.min(6, v-pop(adj[i])));
  if (!adj.slice(0, 6).every((support, p) => fits(adj, possible, b, c, p, support))) return;
  stats.starCuts++;
  if (dump || rows.length < 20) rows.push({adj, possible, b, c});
}

function startP(highP) {
  const d = highP.map(pop);
  if (d[0] < 2 || d[1] < 2 || d[0] > 4 || d[1] > 4) return;
  const edge = Boolean(highP[0] & 2);
  const allowance = d.map((degree, p) => p < 2 ? 4+Number(edge)-degree : 1+pop(highP[p] & 3)-degree);
  if (d.slice(2).some(degree => degree < 1) || allowance.some(x => x < 0)) return;
  const symmetry = [];
  for (const {permutation, remap} of maps) {
    const image = Array(6);
    for (let i = 0; i < 6; i++) image[permutation[i]] = remap[highP[i]];
    const order = compare(image, highP);
    if (order < 0) return;
    if (order === 0) symmetry.push(remap);
  }
  stats.pGraphs++;
  const remaining = d.map((degree, i) => 5-degree-Number(i<2));
  const allowed = Array.from({length: 64}, (_, mask) => mask).filter(mask =>
    bits(mask).every(p => !(highP[p] & mask)));
  const chosen = [];
  function cross(first, bonus) {
    const left = 6-chosen.length;
    if (remaining.some(k => k>left) || bonus+3*left < 16-d[0]-d[1]) return;
    if (!left) {
      if (symmetry.some(remap => compare(chosen.map(mask => remap[mask]).sort((a,b)=>a-b), chosen) < 0)) return;
      completeColumns(highP, chosen);
      return;
    }
    const permitted = remaining.reduce((mask, k, p) => k ? mask | 1 << p : mask, 0);
    const required = remaining.reduce((mask, k, p) => k===left ? mask | 1 << p : mask, 0);
    for (let i = first; i < allowed.length; i++) {
      const mask = allowed[i];
      if ((mask & permitted) !== mask || (mask & required) !== required) continue;
      const h = pop(mask);
      const deficiency = Math.max(0, h-3);
      if (bits(mask).some(p => allowance[p] < deficiency)) continue;
      for (const p of bits(mask)) { remaining[p]--; allowance[p] -= deficiency; }
      chosen.push(mask);
      cross(i, bonus+(1-deficiency)*h);
      chosen.pop();
      for (const p of bits(mask)) { remaining[p]++; allowance[p] += deficiency; }
    }
  }
  cross(0, 0);
}

const pAdj = Array(6).fill(0);
const pEdges = [];
for (let i = 0; i < 6; i++) for (let j = i+1; j < 6; j++) pEdges.push([i,j]);
function pGraphs(index) {
  if (index === pEdges.length) return startP(pAdj);
  pGraphs(index+1);
  const [i,j] = pEdges[index];
  if (pAdj[i] & pAdj[j]) return;
  pAdj[i] |= 1 << j;
  pAdj[j] |= 1 << i;
  pGraphs(index+1);
  pAdj[i] ^= 1 << j;
  pAdj[j] ^= 1 << i;
}
pGraphs(0);
console.log(JSON.stringify({stats,rows}));

require('node:assert/strict').deepEqual(stats, {pGraphs:29, crossingCuts:203, starCuts:0});
