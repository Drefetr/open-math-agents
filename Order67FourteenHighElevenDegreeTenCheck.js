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
const args = process.argv.slice(2);
const countArg = args.find(arg => /^--(?:(?:five|six)-degree-ten|no-isolate|one-isolate)=/.test(arg));
const explicitDegreeTenCount = countArg?.includes('-isolate=');
const oneIsolate = countArg?.startsWith('--one-isolate=');
const countValue = countArg === undefined ? 0 : Number(countArg.split('=')[1]);
const totalDegreeTen = explicitDegreeTenCount ? countValue :
  countArg === undefined ? 4 : countArg.startsWith('--five') ? 5 : 6;
const dGoal = explicitDegreeTenCount ? 0 : countValue;
const terminalTenCap = oneIsolate ? 5 : totalDegreeTen >= 6 ? 4 : 3;
const mustSelectIsolate = oneIsolate && totalDegreeTen === 10;
const types = [[8, 6], [8, 7], [9, 5], [9, 6], [9, 7], [10, 4], [10, 5], [10, 6]];
if (terminalTenCap >= 4) types.unshift([7, 7]);
if (oneIsolate) types.unshift([8, 8]);
const available = [];
const rows = [];
const toggleEdge = (u, v) => {
  adj[u] ^= nibble(v);
  adj[v] ^= nibble(u);
};

function typeProfiles(position, current, b, d, lambda, h, tens) {
  if (b + (6 - current.length) * 10 < 56 || d > 10 || lambda > 2 || tens > terminalTenCap) return;
  if (current.length === 6) {
    if (oneIsolate) {
      if (current[1] === 0) return;
      if (current[0] !== 0 && (mustSelectIsolate || tens !== 2 || current.some(k => {
        const [grade, low] = types[k];
        return grade + low !== 16;
      }))) return;
    }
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
  const isD = b[mark] === 10 && degree[mark] === 4;
  const isolate = oneIsolate && isD ? b.findIndex((bv, v) => bv === 8 && degree[v] === 0) : -1;
  if (oneIsolate && isD) assert.ok(isolate >= 0);
  const grade = b[mark], h = degree[mark], c = grade - h;
  const original = adj[mark];
  const pool = ALL ^ (original | nibble(mark));
  const availableBare = vertices[ALL ^ nibble(mark)].map(v => b[v]).sort((x, y) => y - x);
  const maxSum = [0];
  for (const x of availableBare) maxSum.push(maxSum.at(-1) + x);

  for (let n = Math.max(8, grade, isD ? 11 : 0); n <= 11; n++) {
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
          if (isD) {
            if (mustSelectIsolate && !(support & nibble(isolate))) return false;
            if (vertices[support].filter(v => b[v] === 10).length > terminalTenCap) return false;
          }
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

function ordinaryCaps(b, h, fixed) {
  const known = v => v <= 6 || fixed.includes(v);
  const pure = b.map((bv,v) => Number(known(v) && (bv === 10 && h[v] === 4 || bv === 9 && h[v] === 2)));
  const lowGood = b.map((bv,v) => Boolean(pure[v] || known(v) &&
    (bv === 10 && h[v] === 5 || bv === 9 && h[v] === 3)));
  const cand = new Uint16Array(14);
  for (let v = 0; v < 14; v++) {
    if (pure[v]) continue;
    for (let w = v + 1; w < 14; w++) {
      if (pure[w] || ((v > 0 && v <= 6) && (w > 0 && w <= 6))) continue;
      if ((adj[v] & nibble(w)) || (adj[v] & adj[w])) continue;
      cand[v] |= nibble(w);
      cand[w] |= nibble(v);
    }
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (let v = 0; v < 14; v++) {
      if (!lowGood[v]) continue;
      // Any nonbare edge at this vertex needs a triangle entirely among highs.
      for (const w of vertices[cand[v]]) {
        if (cand[v] & cand[w]) continue;
        cand[v] ^= nibble(w);
        cand[w] ^= nibble(v);
        changed = true;
      }
    }
  }
  for (let v = 0; v < 14; v++) if (lowGood[v] && !cand[v]) pure[v] = 1;
  return {
    pure,
    cost: b.map((bv,v) => pure[v] ? 14 - bv : Math.max(
      bv === 10 ? 1 : 0, lowGood[v] ? 13 - bv - pop[cand[v]] : 0,
    )),
  };
}

function labeledGraph(profile, stat, grade) {
  stat.graphs++;
  const degree = Array.from(adj, m => pop[m]);
  const eligible = W.filter(v => degree[v] >= (dGoal === 1 ? 5 : 4));
  const missing = totalDegreeTen - 1 - profile.tens;
  if (eligible.length < missing) return;
  const pinOmittedIsolate = oneIsolate && profile.current[0] !== 0;
  // Before labeling, omitted vertices with no bare high edges are interchangeable.
  const omittedIsolate = pinOmittedIsolate ? W.find(v => degree[v] === 0) : undefined;
  if (pinOmittedIsolate && omittedIsolate === undefined) return;
  const fixedDs = 1 + profile.current.filter(i => types[i][0] === 10 && types[i][1] === 6).length;
  if (dGoal && (dGoal < fixedDs || dGoal > fixedDs + missing)) return;
  for (const w of W) grade[w] = Math.min(9, degree[w] + 7);
  if (omittedIsolate !== undefined) grade[omittedIsolate] = 8;
  const placed = [];
  function gradeTen(first) {
    if (placed.length < missing) {
      for (let i = first; i <= eligible.length - (missing - placed.length); i++) {
        const w = eligible[i];
        grade[w] = 10;
        placed.push(w);
        gradeTen(i + 1);
        placed.pop();
        grade[w] = Math.min(9, degree[w] + 7);
      }
      return;
    }
    const ds = vertices[ALL].filter(v => grade[v] === 10 && degree[v] === 4);
    if (dGoal && ds.length !== dGoal) return;
    if (explicitDegreeTenCount && ds.length < 2) return;
    if (totalDegreeTen === 5 && ds.length === 5) {
      const mask = ds.reduce((acc, v) => acc | nibble(v), 0);
      if (ds.every(v => !(adj[v] & mask)) || ds.some(v => pop[adj[v] & mask] >= 3)) return;
    }
    let pure, cost;
    if (totalDegreeTen === 5) {
      ({pure, cost} = ordinaryCaps(grade, degree, placed));
    } else {
      pure = grade.map((b, v) => Number((oneIsolate && b === 8 && degree[v] === 0) ||
        (b === 10 && degree[v] === 4) ||
        (chosen.includes(v) && b === 9 && degree[v] === 2)));
      cost = grade.map((b, v) => pure[v] ? 14 - b : b === 10 ? 1 : 0);
    }
    stat.labels++;
    if (placed.every(mark => probe(mark, degree, grade, pure, cost))
        && chosen.every(mark => probe(mark, degree, grade, pure, cost))) {
      stat.residue++;
      rows.push({scope: stat.i, graph: [...adj], grade: [...grade]});
    }
  }
  gradeTen(0);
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
    const unknown = W.filter(w => grade[w] !== 10 &&
      !(oneIsolate && grade[w] === 8 && degree[w] === 0));
    function label(i) {
      if (i === unknown.length) {
        labels++;
        let pure, cost;
        if (totalDegreeTen === 5) {
          ({pure, cost} = ordinaryCaps(grade, degree, W));
        } else {
          pure = grade.map((b, v) =>
            Number((oneIsolate && b === 8 && degree[v] === 0) ||
              (b === 10 && degree[v] === 4) || (b === 9 && degree[v] === 2)));
          cost = grade.map((b, v) => pure[v] ? 14 - b : b === 10 ? 1 : 0);
        }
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

function checkTenResidual({graph, grade}, assert) {
  const gradeTen = vertices[ALL].filter(v => grade[v] === 10);
  const tenMask = gradeTen.reduce((mask, v) => mask | nibble(v), 0);
  const other = ALL ^ tenMask;
  assert.equal(gradeTen.length, 10);
  assert.ok(vertices[other].every(v =>
    grade[v] === 9 && pop[graph[v]] === 2 && !(graph[v] & tenMask)
  ));

  const twins = new Map();
  for (const v of gradeTen) {
    const neighbours = graph[v];
    assert.equal(pop[neighbours], 4);
    assert.equal(neighbours & other, 0);
    twins.set(neighbours, (twins.get(neighbours) || 0) | nibble(v));
  }
  const pairs = [...twins.values()];
  assert.equal(pairs.length, 5);
  assert.ok(pairs.every(pair => pop[pair] === 2));
  for (const [neighbours, pair] of twins) {
    assert.equal(neighbours & pair, 0);
    assert.equal(pairs.filter(p => (p & neighbours) === p).length, 2);
  }
}

const assert = require('node:assert/strict');
const expectedFour = [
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

const expectedFiveLabels = [
  {10: 23171},
  {6: 129649, 9: 2605, 10: 115415, 11: 149754},
  {
    2: 117414, 4: 266975, 5: 831446, 6: 596482, 7: 1275780,
    9: 22853, 10: 102675, 11: 845409, 12: 1028720, 13: 532971,
  },
  {
    0: 773454, 1: 725647, 2: 266037, 3: 1168884, 4: 1116444,
    5: 3684365, 6: 585236, 7: 6280430, 8: 4270019, 9: 17256,
    11: 936349, 12: 5732835, 13: 1198985, 14: 392677, 15: 5266055,
  },
  {
    0: 321028, 1: 282700, 3: 443946, 4: 797044, 5: 2620203,
    7: 4831980, 8: 1600060, 12: 4643181, 14: 173384, 15: 1969692,
  },
];
const expectedSixTotals = [
  [1, 105, 58_590, 8_423],
  [4, 941, 876_599, 146_186],
  [10, 5_409, 9_889_910, 2_227_201],
  [16, 14_471, 21_903_071, 16_966_959],
  [19, 26_343, 28_625_345, 55_493_802],
  [14, 23_770, 27_139_569, 60_098_626],
];

const expectedNoIsolateTotals = new Map([
  [7, [20, 26_448, 28_683_935, 134_035_005, 0, 0, 0]],
  [8, [20, 26_448, 28_683_935, 94_241_177, 0, 0, 0]],
  [9, [20, 26_448, 28_683_935, 46_322_515, 0, 0, 0]],
  [10, [20, 26_448, 28_683_935, 15_193_109, 3, 48, 3]],
]);
const expectedOneIsolateTotals = new Map([
  [7, [17, 4_770, 6_627_366, 14_341_222, 0, 0, 0]],
  [8, [17, 4_770, 6_627_366, 11_563_193, 0, 0, 0]],
  [9, [17, 4_770, 6_627_366, 6_345_162, 0, 0, 0]],
  [10, [16, 4_019, 3_161_391, 2_331_511, 0, 0, 0]],
]);

if (oneIsolate) assert.ok(expectedOneIsolateTotals.has(totalDegreeTen));
else if (explicitDegreeTenCount) assert.ok(expectedNoIsolateTotals.has(totalDegreeTen));
else if (countArg !== undefined) assert.ok(Number.isInteger(dGoal) && dGoal >= 1 && dGoal <= totalDegreeTen);
typeProfiles(0, [], 0, 0, 0, 0, 0);
const expectedProfileCount = oneIsolate ? expectedOneIsolateTotals.get(totalDegreeTen)[0] :
  terminalTenCap === 4 ? 20 : expectedFour.length;
assert.equal(available.length, expectedProfileCount);
const active = args.filter(arg => arg !== '--dump' && arg !== countArg).map(Number);
for (const i of active) assert.ok(Number.isInteger(i) && i >= 0 && i < available.length);
const totals = {profiles: 0, cuts: 0, graphs: 0, labels: 0};
for (const [i, profile] of available.entries()) {
  if (active.length && !active.includes(i)) continue;
  const fixedDs = 1 + profile.current.filter(k => types[k][0] === 10 && types[k][1] === 6).length;
  if (dGoal && (dGoal < fixedDs || dGoal > fixedDs + totalDegreeTen - 1 - profile.tens)) continue;
  const stat = {i, cuts: 0, graphs: 0, labels: 0, residue: 0};
  highCuts(profile, stat);
  console.log(JSON.stringify({...stat, types: profile.current.map(k => types[k]),
    excess: profile.excess, shortage: profile.shortage}));
  if (totalDegreeTen === 4) {
    assert.deepEqual([stat.cuts, stat.graphs, stat.labels, stat.residue], expectedFour[i]);
  } else if (totalDegreeTen === 5) {
    const [cuts, graphs] = expectedFour[i];
    const residue = dGoal === 5 && i === 12 ? 62 : 0;
    assert.deepEqual([stat.cuts, stat.graphs, stat.labels, stat.residue],
      [cuts, graphs, expectedFiveLabels[dGoal - 1][i], residue]);
  } else {
    if (oneIsolate || totalDegreeTen !== 10) assert.equal(stat.residue, 0);
    totals.profiles++;
    totals.cuts += stat.cuts;
    totals.graphs += stat.graphs;
    totals.labels += stat.labels;
  }
}
const {labels, exact} = exactTypes(rows);
if (!explicitDegreeTenCount) assert.equal(exact.length, rows.length);
if (totalDegreeTen === 4) {
  assert.equal(labels, rows.length * 4096);
  for (const row of exact) checkResidual(row, assert);
} else if (totalDegreeTen === 5) {
  assert.equal(labels, rows.length * 1024);
  for (const row of exact) {
    const tens = vertices[ALL].filter(v => row.grade[v] === 10);
    const tenMask = tens.reduce((mask, v) => mask | nibble(v), 0);
    assert.equal(tens.length, 5);
    assert.ok(tens.every(v => pop[row.graph[v]] === 4 && pop[row.graph[v] & tenMask] === 2));
    assert.ok(vertices[ALL ^ tenMask].every(v => row.grade[v] === 9 && pop[row.graph[v]] === 2));
  }
} else if (totalDegreeTen === 6) {
  assert.equal(labels, 0);
  assert.equal(exact.length, 0);
  if (!active.length) assert.deepEqual(Object.values(totals), expectedSixTotals[dGoal - 1]);
  console.log(JSON.stringify({sixSpokeCount: dGoal, ...totals}));
} else {
  if (!active.length) assert.deepEqual(
    [...Object.values(totals), rows.length, labels, exact.length],
    (oneIsolate ? expectedOneIsolateTotals : expectedNoIsolateTotals).get(totalDegreeTen),
  );
  for (const row of exact) checkTenResidual(row, assert);
  console.log(JSON.stringify({degreeTenCount: totalDegreeTen, isolates: oneIsolate ? 1 : 0,
    ...totals, residue: rows.length}));
}
console.log(JSON.stringify({exactLabels: labels, exactProjections: exact.length}));
if (args.includes('--dump')) for (const row of exact) console.log(JSON.stringify(row));
