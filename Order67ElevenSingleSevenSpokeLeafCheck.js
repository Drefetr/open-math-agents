// High-graph replay for one seven-spoke leaf with no five-spoke degree-ten high.
"use strict";

const vertexCount = 13;
const full = (1 << vertexCount) - 1;
const leaf = 12;
const leafBit = 1 << leaf;
const floors = {9: 52, 10: 63, 11: 74};
const rowCaps = [[8, 6, 5], [10, 10, 7, 5], [-1, 11, 10, 9, 6]];
const pop = Array.from({length: full + 1}, (_, mask) => mask.toString(2).replaceAll("0", "").length);
const bits = Array.from({length: full + 1}, (_, mask) =>
  Array.from({length: vertexCount}, (_, i) => i).filter(i => mask & (1 << i)));

function permutations(xs) {
  if (xs.length === 0) return [[]];
  return xs.flatMap((x, i) => permutations(xs.filter((_, j) => i !== j)).map(rest => [x, ...rest]));
}

function probeT(adj, upper, upperLow, center, outsideMask) {
  const original = adj[center];
  function passes(size, selected) {
    const high = bits[selected];
    let raw = 5 * (size - high.length) + high.reduce((sum, i) => sum + upper[i], 0);
    raw -= size === 9 ? 7 : 6;
    let deficit = high.reduce((sum, i) => sum + 7 - upperLow[i], 0);
    for (const u of bits[full ^ (selected | (1 << center))]) {
      const cross = pop[adj[u] & selected];
      raw -= Math.max(0, cross - 2);
      deficit += Math.max(0, 2 - cross);
    }
    return size === 9 ? raw >= 52 : raw >= 63 && deficit <= 8;
  }
  if (passes(9, original)) return true;
  const choices = bits[outsideMask & ~original].filter(i => !(adj[i] & original));
  for (let i = 0; i < choices.length; i++) {
    for (let j = i + 1; j < choices.length; j++) {
      const u = choices[i], v = choices[j];
      if (!(adj[u] & (1 << v)) && passes(10, original | (1 << u) | (1 << v))) return true;
    }
  }
  return false;
}

function retainedRows(adj, center, bare, low) {
  const rows = [];
  const original = adj[center];
  const notOriginal = full ^ (original | (1 << center));
  for (let n = Math.max(9, bare); n <= 11; n++) {
    const steps = n - bare;
    for (let retained = original; ; retained = (retained - 1) & original) {
      const lowCount = Math.max(0, low - steps + pop[original ^ retained]);
      const budget = 5*n + 26 - floors[n] - lowCount;
      if (pop[original ^ retained] <= steps && budget >= 0) {
        const eligible = bits[notOriginal].filter(i => !(adj[i] & retained));
        const eligibleMask = eligible.reduce((sum,i) => sum | (1 << i), 0);
        for (let added = eligibleMask; ; added = (added - 1) & eligibleMask) {
          const selected = retained | added;
          const highCount = pop[selected];
          if (pop[added] <= 2*steps && lowCount <= n - highCount &&
              5*n + 3*highCount + budget >= floors[n] + bare - steps - 2 &&
              bits[added].every(i => !(added & adj[i]))) {
            let shortage = 0, excess = bare - steps - 2;
            for (const u of bits[full ^ (selected | (1 << center))]) {
              const cross = pop[adj[u] & selected];
              shortage += Math.max(0, 2 - cross);
              excess += Math.max(0, cross - 2);
            }
            if (shortage <= budget) rows.push([bits[selected], budget - shortage, floors[n] + excess - 5*(n-highCount)]);
          }
          if (added === 0) break;
        }
      }
      if (retained === 0) break;
    }
  }
  return rows;
}

function supportsType(rows, bare, low) {
  return rows.some(([selected, allowance, required]) => {
    let deficit = 0, highSum = 0;
    for (const u of selected) {
      deficit += 7 - low[u];
      highSum += bare[u];
    }
    return deficit <= allowance && highSum >= required;
  });
}

function satisfiesExactTypes(adj, upper, upperLow, outside, totals) {
  const vRows = retainedRows(adj, leaf, 8, 7);
  if (!supportsType(vRows, upper, upperLow)) return false;
  totals.leaf++;
  const b = upper.slice(), c = upperLow.slice();
  const maxEleven = [];
  for (let mask = 0; mask <= full; mask++) {
    const highCount = pop[mask];
    if (highCount < 5 || highCount > 8 || !bits[mask].every(i => !(mask & adj[i]))) continue;
    let allowance = 7;
    let required = 74 - 5*(11 - highCount);
    for (const u of bits[full ^ mask]) {
      const cross = pop[adj[u] & mask];
      allowance -= Math.max(0, 2-cross);
      required += Math.max(0, cross-2);
    }
    if (allowance >= 0) maxEleven.push([bits[mask], allowance, required]);
  }
  if (!supportsType(maxEleven, upper, upperLow)) return false;
  totals.maxEleven++;
  const cached = new Map();
  function bareProbe(u, bare, low) {
    const key = 100*u + 10*bare + low;
    if (!cached.has(key)) cached.set(key, retainedRows(adj, u, bare, low));
    return cached.get(key);
  }
  function localHubFits(u) {
    const selected = adj[u];
    if ((selected & leafBit) || bits[selected].some(i => b[i] === 10)) return false;
    const selectedHighs = bits[selected];
    if (selectedHighs.length < 6 || selectedHighs.length > 7) return false;
    const charge = selectedHighs.reduce((sum, i) => sum + 6 - c[i], 0);
    if (charge > 2) return false;
    if (!supportsType(bareProbe(u, 10, c[u]), b, c)) return false;
    let ordinaryUpper = 0;
    for (const i of selectedHighs) {
      const rowCap = rowCaps[6-c[i]]?.[pop[adj[i]]-1];
      if (rowCap === undefined || rowCap < 0) return false;
      ordinaryUpper += rowCap;
    }
    return ordinaryUpper >= 14*selectedHighs.length-52;
  }
  function assign(index) {
    if (index === outside.length - 1) {
      if (!supportsType(vRows, b, c) || !supportsType(maxEleven, b, c)) return false;
      for (let i = 0; i < vertexCount; i++) {
        if (b[i] === 10 && !localHubFits(i)) return false;
        if (b[i] === 9 && !supportsType(bareProbe(i, 9, c[i]), b, c)) return false;
      }
      return true;
    }
    const u = outside[index], degree = pop[adj[u]];
    for (let value = Math.max(6,degree); value <= upper[u]; value++) {
      b[u] = value;
      c[u] = value-degree;
      if (assign(index+1)) return true;
    }
    return false;
  }
  return assign(0);
}

function run(t, mateInSpokes) {
  const outsideCount = 12 - t;
  const outside = Array.from({length: outsideCount}, (_, i) => 1 + t + i);
  const outsideMask = outside.reduce((mask, i) => mask | (1 << i), 0);
  const outsideChoices = 1 << outsideCount;
  const leafColumn = outsideChoices >> 1;
  const maxDef = mateInSpokes ? 2 : 1;
  const allowedRows = [];
  for (let deficit = 0; deficit <= maxDef; deficit++) {
    for (let row = 0; row < outsideChoices; row++) {
      if (!mateInSpokes && (row & leafColumn)) continue;
      const cap = rowCaps[deficit][pop[row]];
      if (cap !== undefined && cap >= 0) allowedRows.push({row, deficit, cap});
    }
  }
  const firstMoving = mateInSpokes ? 0 : 1;
  const others = Array.from({length: outsideCount - firstMoving - 1}, (_, i) => i + firstMoving);
  const relabelings = permutations(others).map(order => {
    const rowPermutation = Array.from({length: outsideCount}, (_, i) => i);
    for (let i = 0; i < order.length; i++) rowPermutation[others[i]] = order[i];
    return Array.from({length: outsideChoices}, (_, mask) =>
      bits[mask].reduce((m, i) => m | (1 << rowPermutation[i]), 0));
  });
  const rows = [];
  const cols = new Array(outsideCount).fill(0);
  let cuts = 0, completions = 0, survivors = 0;
  const totals = {optimisticT: 0, leaf: 0, maxEleven: 0};

  function evaluate(deficit) {
    if (cols.reduce((sum, degree) => sum + Math.min(degree, 2), 0) < 21 - 2 * t + deficit) return;
    const orderKey = rows.map(({row, deficit}) => row + deficit * outsideChoices);
    for (const permutation of relabelings) {
      const next = rows.map(({row, deficit}) => permutation[row] + deficit * outsideChoices).sort((a, b) => a - b);
      let i = 0;
      while (i < t && next[i] === orderKey[i]) i++;
      if (i < t && next[i] < orderKey[i]) return;
    }
    cuts++;
    const adj = new Array(vertexCount).fill(0);
    const upper = new Array(vertexCount);
    const upperLow = new Array(vertexCount);
    upper[0] = 10;
    upperLow[0] = 10 - t;
    upper[leaf] = 8;
    upperLow[leaf] = 7;
    for (let i = 0; i < t; i++) {
      const {row, deficit} = rows[i];
      adj[0] |= 1 << (i + 1);
      adj[i + 1] = 1 | (row << (t + 1));
      upperLow[i + 1] = 6 - deficit;
      upper[i + 1] = upperLow[i + 1] + 1 + pop[row];
      for (const j of bits[row]) adj[outside[j]] |= 1 << (i + 1);
    }
    if (!mateInSpokes) {
      adj[leaf] = 1 << outside[0];
      adj[outside[0]] |= leafBit;
    }
    const allowedEdges = [];
    for (let i = 0; i < outsideCount - 1; i++) {
      for (let j = i + 1; j < outsideCount - 1; j++) {
        if (!(adj[outside[i]] & adj[outside[j]])) allowedEdges.push([outside[i], outside[j]]);
      }
    }

    function fill(i) {
      if (i === allowedEdges.length) {
        completions++;
        for (const other of outside.slice(0, -1)) {
          const degree = pop[adj[other]];
          upper[other] = degree >= 6 ? 10 : Math.min(9, degree + 6);
          upperLow[other] = upper[other] - degree;
        }
        for (let j = 1; j <= t; j++) {
          if (upper[j] === 9 && upperLow[j] === 6 && !probeT(adj, upper, upperLow, j, outsideMask)) return;
        }
        totals.optimisticT++;
        if (!satisfiesExactTypes(adj, upper, upperLow, outside, totals)) return;
        survivors++;
        return;
      }
      const [u, v] = allowedEdges[i];
      fill(i + 1);
      if (adj[u] & adj[v]) return;
      adj[u] |= 1 << v;
      adj[v] |= 1 << u;
      fill(i + 1);
      adj[u] ^= 1 << v;
      adj[v] ^= 1 << u;
    }
    fill(0);
  }

  function collect(left, first, deficit, cap, leafCross) {
    if (left === 0) {
      if (cap >= 14*t - 52 && leafCross === Number(mateInSpokes)) evaluate(deficit);
      return;
    }
    for (let i = first; i < allowedRows.length; i++) {
      const item = allowedRows[i];
      const cross = leafCross + Number(Boolean(item.row & leafColumn));
      if (deficit + item.deficit > maxDef || cross > 1) continue;
      if (cap + item.cap + 8*(left-1) + 2*(maxDef-deficit-item.deficit) < 14*t - 52) continue;
      rows.push(item);
      for (const j of bits[item.row]) cols[j]++;
      collect(left-1, i, deficit+item.deficit, cap+item.cap, cross);
      for (const j of bits[item.row]) cols[j]--;
      rows.pop();
    }
  }
  collect(t, 0, 0, 0, 0);
  console.log({t, mateInSpokes, cuts, completions, ...totals, survivors});
  if (survivors !== 0) process.exitCode = 1;
}

for (const t of [6,7]) {
  for (const mateInSpokes of [false,true]) run(t, mateInSpokes);
}
