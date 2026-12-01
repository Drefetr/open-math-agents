const fs = require('node:fs');
const m = 7;
const n = 14;
const P = [...Array(m).keys()];
const U = P.map(i => i + m);
const PM = (1 << m) - 1;
const ALL = (1 << n) - 1;
const bit = i => 1 << i;
const sum = a => a.reduce((x, y) => x + y, 0);
const bits = [[]];
const count = new Uint8Array(ALL + 1);
for (let mask = 1; mask <= ALL; mask++) {
  const first = mask & -mask;
  bits[mask] = [31 - Math.clz32(first), ...bits[mask ^ first]];
  count[mask] = count[mask ^ first] + 1;
}
const graphList = JSON.parse(fs.readFileSync(0, 'utf8'));
const pairs = P.flatMap(a => P.filter(b => b > a).map(b => [a, b]));
const permutations = [];
function permute(prefix, rest) {
  if (!rest.length) { permutations.push(prefix); return; }
  for (const i of rest) permute([...prefix, i], rest.filter(j => j !== i));
}
permute([], P);

function adjacency(edges) {
  const result = Array(m).fill(0);
  for (const [i, j] of edges) { result[i] |= bit(j); result[j] |= bit(i); }
  return result;
}

const pGraphs = new Map();
const stats = {atlas: graphList.length, pGraphs: 0, pRaw: 0, profiles: 0, fullCuts: 0, stars: 0};
for (const edges of graphList) {
  const adj = adjacency(edges);
  const e = adj.map(mask => 5 - count[mask]);
  if (e.some(d => d < 0 || d > 4)) continue;
  stats.pGraphs++;
  if (P.some(p => sum(bits[PM ^ (adj[p] | bit(p))].map(w => Math.max(0, count[adj[p] & adj[w]] - 2))) > 4 - e[p])) continue;
  stats.pRaw++;
  const masks = Array.from({length: m + 1}, () => []);
  for (let mask = 0; mask <= PM; mask++) {
    if (!bits[mask].every(p => e[p] && !(adj[p] & mask))) continue;
    const excess = sum(bits[PM ^ mask].map(p => Math.max(0, count[adj[p] & mask] - 2)));
    masks[count[mask]].push({mask, excess});
  }
  const pPairs = pairs.filter(([p, q]) => !(adj[p] & bit(q))).map(([p, q]) => [p, q, count[adj[p] & adj[q]]]);
  const I = sum(e);
  if (!pGraphs.has(I)) pGraphs.set(I, []);
  pGraphs.get(I).push({adj, e, squares: sum(e.map(d => d*d)), masks, pPairs});
}

const needed = new Map([...pGraphs].map(([i, ps]) => [i, 2*m*(n-m) + Math.min(...ps.map(p => p.squares))]));
const residual = [];
const details = [];
for (const edges of graphList) {
  const adj = adjacency(edges);
  const lambda = adj.map(mask => count[mask]);
  const autos = permutations.filter(p => pairs.every(([a, b]) => !!(adj[a] & bit(b)) === !!(adj[p[a]] & bit(p[b]))));
  const choices = lambda.map(l => Array.from({length: 10-l}, (_,k) => {
    const c = Math.min(6, 9-k-l);
    return {k, c, d: k*(c-5), w: k*(c+l+2)};
  }));
  const maximumD = Array.from({length: m + 1}, () => Array(4*m + 1).fill(-Infinity));
  const maximumW = Array.from({length: m + 1}, () => Array(4*m + 1).fill(-Infinity));
  maximumD[m][0] = maximumW[m][0] = 0;
  for (let i = m - 1; i >= 0; i--) {
    for (let r = 0; r <= 4*m; r++) for (const a of choices[i]) {
      if (a.k > r) continue;
      maximumD[i][r] = Math.max(maximumD[i][r], a.d + maximumD[i+1][r-a.k]);
      maximumW[i][r] = Math.max(maximumW[i][r], a.w + maximumW[i+1][r-a.k]);
    }
  }
  const k = Array(m), c = Array(m);
  const before = {...stats};
  function profiles(i, I, D, W) {
    if (![...needed].some(([end, target]) => end >= I && D + maximumD[i][end-I] >= 0 && W + maximumW[i][end-I] >= target)) return;
    if (i < m) {
      for (const a of choices[i]) { k[i] = a.k; c[i] = a.c; profiles(i+1, I+a.k, D+a.d, W+a.w); }
      return;
    }
    const code = k.join('');
    if (autos.some(p => p.map(a => k[a]).join('') < code)) return;
    stats.profiles++;
    const b = U.map((_, i) => c[i] + k[i] + lambda[i]);
    for (const pGraph of pGraphs.get(I)) {
      const cap = W - 2*m*(n-m) - pGraph.squares;
      if (cap < 0 || k.some(v => !pGraph.masks[v]?.length)) continue;
      const order = P.slice().sort((a, b) => pGraph.masks[k[a]].length - pGraph.masks[k[b]].length);
      const rem = [...pGraph.e];
      const partialD = Array(m).fill(0);
      const K = Array(m).fill(0);
      const selected = Array(m).fill(0);

      function finish() {
        stats.fullCuts++;
        const H = pGraph.adj.map((row, p) => row | (selected[p] << m)).concat(adj.map((row, u) => (row << m) | K[u]));
        for (const p of P) {
          const outside = bits[ALL ^ (H[p] | bit(p))];
          const known = outside.map(u => count[H[u] & H[p]]);
          const shortage = sum(known.map(d => Math.max(0, 2 - d)));
          const excess = sum(known.map(d => Math.max(0, d - 2)));
          if (shortage > partialD[p] || excess > 4 - sum(bits[selected[p]].map(u => 10-b[u]))) return;
        }
        stats.stars++;
        residual.push({adj: H, b: P.map(()=>10).concat(b), c: P.map(()=>5).concat(c)});
      }

      function cross(i, slack) {
        if (i === m) { finish(); return; }
        const u = order[i], left = m - i - 1;
        const available = P.reduce((mask, p) => mask | (rem[p] ? bit(p) : 0), 0);
        const mandatory = P.reduce((mask, p) => mask | (rem[p] > left ? bit(p) : 0), 0);
        const blocked = bits[adj[u]].reduce((mask, v) => mask | K[v], 0);
        for (const {mask, excess} of pGraph.masks[k[u]]) {
          if ((mask & ~available) || (mandatory & ~mask) || (blocked & mask) || excess > slack) continue;
          K[u] = mask;
          for (const p of bits[mask]) { rem[p]--; selected[p] |= bit(u); partialD[p] += c[u]-5; }
          let shortP = 0;
          for (const [p, q, old] of pGraph.pPairs) {
            const optimistic = old + count[selected[p]&selected[q]] + Math.min(rem[p], rem[q]);
            shortP += 2*Math.max(0, 2-optimistic);
          }
          if (shortP <= slack - excess && P.every(p => partialD[p] + rem[p] >= 0)) cross(i+1, slack-excess);
          for (const p of bits[mask]) { rem[p]++; selected[p] ^= bit(u); partialD[p] -= c[u]-5; }
        }
        K[u] = 0;
      }
      cross(0, cap);
    }
  }
  profiles(0, 0, 0, 0);
  if (stats.profiles > before.profiles) details.push({edges, profiles: stats.profiles-before.profiles, cuts: stats.fullCuts-before.fullCuts, stars: stats.stars-before.stars});
}
console.log(JSON.stringify(stats));
if (process.argv.includes('--detail')) for (const row of details) console.log(JSON.stringify(row));
if (process.argv.includes('--dump')) for (const row of residual) console.log(JSON.stringify(row));
if (stats.stars) process.exitCode = 1;
