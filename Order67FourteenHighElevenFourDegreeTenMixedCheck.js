const ALL = (1 << 14) - 1;
const nibble = i => 1 << i;
const pop = new Uint8Array(ALL + 1);
const vertices = [[]];
for (let mask = 1; mask <= ALL; mask++) {
  const first = mask & -mask;
  pop[mask] = pop[mask ^ first] + 1;
  vertices.push([31 - Math.clz32(first), ...vertices[mask ^ first]]);
}
const adj = new Uint16Array(14);
const W = [7, 8, 9, 10, 11, 12, 13];
const MARK = 0;
const chosen = [1, 2, 3, 4, 5, 6];
const hFloor = {9: 52, 10: 63, 11: 74};
const types = [[8, 6], [8, 7], [9, 5], [9, 6], [9, 7], [10, 4], [10, 5], [10, 6]];
const available = [];
const rows = [];
const toggleEdge = (u, v) => {
  adj[u] ^= nibble(v);
  adj[v] ^= nibble(u);
};

function typeProfiles(position, current, b, d, lambda, h, tens) {
  if (b + (6 - current.length) * 10 < 56 || d > 10 || lambda > 2 || tens > 3) return;
  if (current.length === 6) {
    for (let excess = 0; excess <= b - 56; excess++) {
      const shortage = excess - h + 18;
      if (shortage >= 0 && shortage + d <= 10) {
        available.push({current: [...current], excess, shortage, tens});
      }
    }
    return;
  }
  for (let k = position; k < types.length; k++) {
    const [bare, low] = types[k];
    current.push(k);
    typeProfiles(k, current, b + bare, d + 8 - low, lambda + 16 - bare - low,
      h + bare - low, tens + Number(bare === 10));
    current.pop();
  }
}

function probe(mark, degree, b, pure, cost) {
  const grade = b[mark], h = degree[mark], c = grade - h;
  const original = adj[mark];
  const pool = ALL ^ (original | nibble(mark));
  const availableBare = vertices[ALL ^ nibble(mark)].map(v => b[v]).sort((x, y) => y - x);
  const maxSum = [0];
  for (const x of availableBare) maxSum.push(maxSum.at(-1) + x);

  for (let n = Math.max(8, grade, grade === 10 && pure[mark] ? 11 : 0); n <= 11; n++) {
    const moves = n - grade;
    for (let retained = original; ; retained = (retained - 1) & original) {
      const k = pop[retained], lost = h - k;
      if (lost <= moves) {
        const r = Math.max(0, c - moves + lost);
        const centered = Math.max(0, k + r - 2);
        const maxT = Math.min(n - r, h + 2 * moves - lost);
        let additions = pool;
        if (grade === 10 && lost === 1) {
          const removed = original ^ retained;
          for (const u of vertices[additions]) if (pure[u] && !(adj[u] & removed)) additions ^= nibble(u);
        }
        for (const u of vertices[retained]) additions &= ~adj[u];
        const floor = n === 8 ? 0 : hFloor[n];
        function exact(support, t) {
          let sum = 5 * (n - t) - centered;
          let cap = 5 * n + 28 + t - r - floor;
          let ordinary = centered;
          for (const u of vertices[support]) {
            sum += b[u];
            cap -= 8 + degree[u] - b[u];
            ordinary += cost[u];
          }
          if (n !== 8 && (sum < floor || cap < 0)) return false;
          for (const u of vertices[ALL ^ (support | nibble(mark))]) {
            const contacts = pop[adj[u] & support];
            const excess = Math.max(0, contacts - 2);
            sum -= excess;
            ordinary += excess;
            cap -= Math.max(0, 2 - contacts);
          }
          return (n === 8 || sum >= floor && cap >= 0) && ordinary <= 17 * n - 134;
        }
        function extend(left, support, size, t) {
          if (!left) return exact(support, t);
          while (pop[size] >= left) {
            const first = size & -size;
            const i = 31 - Math.clz32(first);
            size ^= first;
            if (extend(left - 1, support | first, size & ~adj[i], t)) return true;
          }
          return false;
        }
        for (let t = k; t <= maxT; t++) {
          if (n !== 8 && maxSum[t] + 5 * (n - t) - centered < floor) continue;
          if (extend(t - k, retained, additions, t)) return true;
        }
      }
      if (!retained) break;
    }
  }
  return false;
}

function labeledGraph(profile, stat, grade) {
  stat.graphs++;
  const degree = Array.from(adj, m => pop[m]);
  const extra = profile.tens === 3 ? [-1] : W.filter(w => degree[w] >= 4);
  if (!extra.length) return;
  for (const w of W) grade[w] = Math.min(9, degree[w] + 7);
  for (const tenslot of extra) {
    if (tenslot >= 0) grade[tenslot] = 10;
    const pure = grade.map((b, v) => Number((b === 10 && degree[v] === 4) ||
      (chosen.includes(v) && b === 9 && degree[v] === 2)));
    const cost = grade.map((b, v) => pure[v] ? 14 - b : b === 10 ? 1 : 0);
    stat.labels++;
    if (chosen.every(mark => probe(mark, degree, grade, pure, cost))
        && (tenslot < 0 || probe(tenslot, degree, grade, pure, cost))) {
      stat.residue++;
      rows.push({scope: stat.i, graph: [...adj], grade: [...grade]});
    }
    if (tenslot >= 0) grade[tenslot] = Math.min(9, degree[tenslot] + 7);
  }
  for (const w of W) grade[w] = 9;
}

function complete(profile, cut, stat, grade) {
  stat.cuts++;
  cut.forEach((mask, j) => {
    for (const v of vertices[mask]) toggleEdge(v, W[j]);
  });
  const edges = W.flatMap((w, i) => W.slice(i + 1).filter(v => !(adj[v] & adj[w])).map(v => [w, v]));
  function visit(n) {
    if (n === edges.length) {
      labeledGraph(profile, stat, grade);
      return;
    }
    visit(n + 1);
    const [u, v] = edges[n];
    if (adj[u] & adj[v]) return;
    toggleEdge(u, v);
    visit(n + 1);
    toggleEdge(u, v);
  }
  visit(0);
  cut.forEach((mask, j) => {
    for (const v of vertices[mask]) toggleEdge(v, W[j]);
  });
}

function highCuts(profile, stat) {
  const [numbers, bare] = [
    [4, ...profile.current.map(index => types[index][0] - types[index][1])],
    [10, ...profile.current.map(index => types[index][0]), ...Array(7).fill(9)],
  ];
  const grade = Uint8Array.from(bare);
  const masks = Array.from({length: 64}, (_, i) => (i << 1)).filter(m => pop[m] <= 2 + profile.excess);
  for (let old = 0; old < 64; old++) {
    if (pop[old] !== 4) continue;
    const have = old << 1;
    if (chosen.some(v => v > 1 && profile.current[v - 2] === profile.current[v - 1]
      && (have & nibble(v)) && !(have & nibble(v - 1)))) continue;
    if (vertices[have].some(v => !numbers[v])) continue;
    const remaining = [...numbers];
    for (const v of vertices[have]) {
      remaining[v]--;
      toggleEdge(MARK, v);
    }
    function cut(at, prefix, e, s) {
      if (prefix.length === 7) {
        if (e === profile.excess && s === profile.shortage && remaining.slice(1).every(x => !x)) {
          complete(profile, prefix, stat, grade);
        }
        return;
      }
      for (let index = at; index < masks.length; index++) {
        const m = masks[index];
        const nextE = e + Math.max(0, pop[m] - 2);
        const nextS = s + Math.max(0, 2 - pop[m]);
        if (nextE > profile.excess || nextS > profile.shortage) continue;
        if (vertices[m].some(v => !remaining[v])) continue;
        for (const v of vertices[m]) remaining[v]--;
        if (remaining.slice(1).every(x => x <= 6 - prefix.length)) {
          prefix.push(m);
          cut(index, prefix, nextE, nextS);
          prefix.pop();
        }
        for (const v of vertices[m]) remaining[v]++;
      }
    }
    cut(0, [], 0, 0);
    for (const v of vertices[have]) toggleEdge(MARK, v);
  }
}

function exactTypes(rows) {
  const H = vertices[ALL];
  const exact = [];
  let labels = 0;
  for (const row of rows) {
    adj.set(row.graph);
    const degree = Array.from(adj, m => pop[m]);
    const grade = [...row.grade];
    const unknown = W.filter(w => grade[w] !== 10);
    function label(i) {
      if (i === unknown.length) {
        labels++;
        const pure = grade.map((b, v) =>
          Number((b === 10 && degree[v] === 4) || (b === 9 && degree[v] === 2)));
        const cost = grade.map((b, v) => pure[v] ? 14 - b : b === 10 ? 1 : 0);
        if (H.every(v => probe(v, degree, grade, pure, cost))) {
          exact.push({graph: row.graph, grade: [...grade]});
        }
        return;
      }
      const w = unknown[i];
      for (let b = row.grade[w]; b >= Math.max(6, degree[w]); b--) {
        grade[w] = b;
        label(i + 1);
      }
    }
    label(0);
  }
  return {labels, exact};
}

function checkResidual({graph, grade}, assert) {
  const highDegree = graph.map(m => pop[m]);
  const bareLow = grade.map((b, v) => b - highDegree[v]);
  const type = new Map();
  for (let v = 0; v < 14; v++) {
    const key = `${grade[v]},${bareLow[v]}`;
    type.set(key, (type.get(key) || 0) + 1);
  }
  assert.deepEqual(type, new Map([['10,6', 2], ['10,5', 2], ['9,6', 4], ['9,7', 6]]));
  const core = vertices[ALL].filter(v =>
    (grade[v] === 10 && bareLow[v] === 5) || (grade[v] === 9 && bareLow[v] === 6));
  const inducedMask = core.reduce((mask, v) => mask | nibble(v), 0);
  const right = graph[core[0]] & inducedMask;
  const left = inducedMask ^ right;
  assert.equal(pop[right], 3);
  assert.ok(vertices[left].every(v => (graph[v] & inducedMask) === right));
  assert.ok(vertices[right].every(v => (graph[v] & inducedMask) === left));
}

const assert = require('node:assert/strict');
const expected = [
  [428, 734974, 734974, 0],
  [424, 672489, 672489, 0],
  [224, 124257, 124257, 0],
  [600, 1309571, 1309571, 0],
  [335, 453762, 1563582, 0],
  [631, 1388918, 5002289, 0],
  [346, 281174, 878963, 18],
  [1014, 3036889, 9854073, 0],
  [3770, 3687723, 3687723, 0],
  [84, 18906, 41994, 0],
  [105, 58590, 171289, 0],
  [406, 517929, 1451665, 0],
  [751, 3465975, 10281483, 0],
  [1513, 543510, 543510, 0],
  [232, 374217, 374217, 0],
  [3608, 5234187, 5234187, 0],
];
typeProfiles(0, [], 0, 0, 0, 0, 0);
assert.equal(available.length, expected.length);
const active = process.argv.slice(2).filter(arg => arg !== '--dump').map(Number);
for (const i of active) assert.ok(Number.isInteger(i) && i >= 0 && i < available.length);
for (const [i, profile] of available.entries()) {
  if (active.length && !active.includes(i)) continue;
  const stat = {i, cuts: 0, graphs: 0, labels: 0, residue: 0};
  highCuts(profile, stat);
  console.log(JSON.stringify({...stat, types: profile.current.map(k => types[k]),
    excess: profile.excess, shortage: profile.shortage}));
  assert.deepEqual([stat.cuts, stat.graphs, stat.labels, stat.residue], expected[i]);
}
const {labels, exact} = exactTypes(rows);
assert.equal(labels, rows.length * 4096);
assert.equal(exact.length, rows.length);
for (const row of exact) checkResidual(row, assert);
console.log(JSON.stringify({exactLabels: labels, exactProjections: exact.length}));
if (process.argv.includes('--dump')) {
  for (const row of exact) console.log(JSON.stringify(row));
}
