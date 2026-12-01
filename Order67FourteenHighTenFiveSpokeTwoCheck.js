const ALL = (1 << 14) - 1;
const p = 0, q = 1, A = [2, 3, 4, 5], B = [6, 7, 8, 9];
const x = 10, y = 11, z = 12, w = 13;
const P = [p, q], Z = [z, w];
const ids = [[]], size = new Uint8Array(ALL + 1);
for (let mask = 1; mask <= ALL; mask++) {
  const bit = mask & -mask;
  ids.push([31 - Math.clz32(bit), ...ids[mask ^ bit]]);
  size[mask] = size[mask ^ bit] + 1;
}
const bit = i => 1 << i;
const masks = side => Array.from({length: 16}, (_, m) => m)
  .filter(m => size[m] <= 2).map(m => ids[m].reduce((mask, j) => mask | bit(side[j]), 0));
const cuts = masks(A).flatMap(a => masks(B).map(b => a | b));
const stats = {cuts: 0, graphs: 0, stars: 0, grades: 0, growth: 0, leaves: 0, uniqueLeaves: 0};
const groups = {};
const residue = [];

function inspect(adj) {
  const h = adj.map(m => size[m]);
  const mA = A.reduce((m, i) => m | bit(i), 0), mB = B.reduce((m, i) => m | bit(i), 0);
  if ([...A, ...B].some(i => h[i] < 3 || h[i] > 9)) return;
  if (P.some(i => ids[ALL ^ (adj[i] | bit(i))].some(j => size[adj[j] & adj[i]] > 2))) return;
  const b = [10, 10, ...Array(8).fill(9), Math.min(9, 6 + h[x]), Math.min(9, 6 + h[y]), 7 + h[z], 7 + h[w]];
  const c = b.map((grade, i) => grade - h[i]);
  if (c[x] < 0 || c[y] < 0) return;
  const key = `${size[adj[x] & (mA | mB)]},${size[adj[y] & (mA | mB)]};${[z, w].map(i => h[i] ? ids[adj[i]][0] < x ? 'S' : ids[adj[i]][0] < z ? 'U' : 'Z' : 'I').join('')}`;
  const group = groups[key] ??= {graphs: 0, stars: 0, grades: 0, growth: 0, leaves: 0, uniqueLeaves: 0};
  stats.graphs++; group.graphs++;

  function fits(mark, support, n, r, centered, cost = null) {
    let effective = 5 * (n - size[support]);
    let deficit = 0;
    let ordinary = centered;
    for (const i of ids[support]) {
      effective += b[i]; deficit += 7 - c[i];
      ordinary += cost ? cost[i] : 0;
    }
    let excess = centered;
    for (const i of ids[ALL ^ (support | bit(mark))]) {
      const contacts = size[adj[i] & support];
      excess += Math.max(0, contacts - 2);
      ordinary += Math.max(0, contacts - 2);
      deficit += Math.max(0, 2 - contacts);
    }
    if (n === 8) return ordinary <= 2;
    const floor = n === 9 ? 52 : 63;
    return effective - excess >= floor && deficit <= 5 * n + 28 - r - floor &&
      (!cost || ordinary <= (n === 9 ? 19 : 36));
  }

  if (!P.every(i => fits(i, adj[i], 10, 5, 8))) return;
  stats.stars++; group.stars++;

  function grows(mark, cost) {
    const original = adj[mark], initial = b[mark];
    const visited = new Set();
    function visit(n, support, r) {
      const key = (n * 8 + r) * (ALL + 1) + support;
      if (visited.has(key)) return false;
      visited.add(key);
      const center = Math.max(0, r + size[original & support] - 2, 2 * initial - n - 2);
      if (n >= 8 && fits(mark, support, n, r, center, cost)) return true;
      if (n === 10) return false;
      const options = ids[ALL ^ (support | bit(mark))];
      function extend(kept, r1, maxNew) {
        if (visit(n + 1, kept, r1)) return true;
        const previous = [];
        for (const i of options) {
          if (adj[i] & kept) continue;
          const support1 = kept | bit(i);
          if (visit(n + 1, support1, r1)) return true;
          if (maxNew === 2 && previous.some(j => !(adj[i] & bit(j)) && visit(n + 1, support1 | bit(j), r1))) return true;
          previous.push(i);
        }
        return false;
      }
      return extend(support, r, 1) || (n > size[support] && extend(support, Math.max(0, r - 1), 2)) ||
        ids[support].some(i => extend(support ^ bit(i), r, 2));
    }
    return visit(initial, original, c[mark]);
  }

  function leafFails(mark, cost) {
    if (h[mark] !== 1) return false;
    const [parent] = ids[adj[mark]];
    if (b[parent] < 9) return false;
    const pool = ids[ALL ^ (adj[parent] | bit(parent))];
    for (let i = 0; i < pool.length; i++) for (let j = i + 1; j < pool.length; j++) for (let k = j + 1; k < pool.length; k++) {
      const support = bit(parent) | bit(pool[i]) | bit(pool[j]) | bit(pool[k]);
      if ([pool[i], pool[j], pool[k]].every(u => !(adj[u] & support)) && fits(mark, support, 10, 5, 4, cost)) return false;
    }
    return true;
  }

  const upperX = b[x], upperY = b[y];
  for (b[x] = upperX; b[x] >= Math.max(6, h[x]); b[x]--) for (b[y] = upperY; b[y] >= Math.max(6, h[y]); b[y]--) {
    c[x] = b[x] - h[x]; c[y] = b[y] - h[y];
    const cost = b.map((grade, i) => i < 2 ? 4 : grade === 9 ? c[i] === 6 ? 5 : 2 : grade === 8 && h[i] <= 2 ? 3 : 0);
    if (!P.every(i => fits(i, adj[i], 10, 5, 8, cost))) continue;
    stats.grades++; group.grades++;
    if ([...A, ...B, x, y, z, w].some(i => !grows(i, cost))) continue;
    stats.growth++; group.growth++;
    const lowGood = b.every((grade, i) => i < 2 || grade === 9 && (c[i] === 6 || c[i] === 5) || grade === 8 && c[i] === 7);
    const failedLeaf = Z.find(i => leafFails(i, cost));
    if (lowGood && failedLeaf !== undefined) { stats.leaves++; group.leaves++; continue; }
    const allT = [...A, ...B, x, y].every(i => b[i] === 9 && c[i] === 6);
    if (allT && Z.every(i => h[i] === 1) && Z.some(i => adj[i] & (mA | mB))) {
      stats.uniqueLeaves++; group.uniqueLeaves++; continue;
    }
    residue.push({key, adj, b: [...b], c: [...c], failedLeaf});
  }
}

const parents = [null, ...A, ...B, x, y];
for (const missing of [0, 1]) for (const cutX of cuts) for (const cutY of cuts) {
  const base = Array(14).fill(0);
  function edge(adj, a, b) { adj[a] |= bit(b); adj[b] |= bit(a); }
  edge(base, p, q);
  A.forEach(i => edge(base, p, i));
  B.forEach(i => edge(base, q, i));
  for (let j = 0; j < 4 - missing; j++) edge(base, A[j], B[j]);
  for (const i of ids[cutX]) edge(base, i, x);
  for (const i of ids[cutY]) edge(base, i, y);
  if ([x, y].some(i => ids[base[i]].some(j => base[i] & base[j]))) continue;
  const notCovered = [...A, ...B].filter(i => size[base[i]] < 3).length;
  if (notCovered > 2) continue;
  for (const joined of [false, true]) {
    if (joined && (base[x] & base[y])) continue;
    const xy = [...base];
    if (joined) edge(xy, x, y);
    for (const zParent of parents) for (const wParent of parents) {
      const side = i => i !== null && i < x;
      const sideLeaves = Number(side(zParent)) + Number(side(wParent));
      if (sideLeaves < Math.max(notCovered, 2 * missing)) continue;
      const adj = [...xy];
      if (zParent !== null) edge(adj, z, zParent);
      if (wParent !== null) edge(adj, w, wParent);
      stats.cuts++;
      inspect(adj);
      if (zParent === null && wParent === null) {
        const paired = [...adj];
        edge(paired, z, w);
        inspect(paired);
      }
    }
  }
}
console.log(JSON.stringify({stats, residue: residue.length}));
if (process.argv.includes('--dump')) {
  console.log(JSON.stringify(groups));
  for (const row of residue) console.log(JSON.stringify(row));
}
if (residue.length) process.exitCode = 1;
