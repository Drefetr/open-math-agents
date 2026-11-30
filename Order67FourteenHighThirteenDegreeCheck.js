"use strict";

// Check both remaining grade-thirteen profiles at fourteen highs and independence thirteen.
const pop = new Uint8Array(1 << 14);
for (let mask = 1; mask < pop.length; mask++) pop[mask] = pop[mask >>> 1] + (mask & 1);
const firstVertex = (mask) => 31 - Math.clz32(mask & -mask);
function members(mask) {
  const result = [];
  for (; mask; mask &= mask - 1) result.push(firstVertex(mask));
  return result;
}
const all = (1 << 14) - 1;
const floor = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95};

function search(m) {
  const sSize = 13 - m;
  const startW = 1 + sSize;
  const highS = ((1 << sSize) - 1) << 1;
  const maximumDeficit = 11 - 2 * m;
  const counts = {rowMultisets: 0, completedCuts: 0, types: 0, leafPass: 0, survivor: 0};
  const examples = [];
  const degree = Array(14).fill(0);
  const low = Array(14).fill(0);
  degree[0] = 13;
  low[0] = m;
  const allowedRows = [];
  for (let deficit = 1; deficit <= maximumDeficit; deficit++) {
    for (let mask = 0; mask < 1 << m; mask++) {
      const c = 8 - deficit;
      const b = c + 1 + pop[mask];
      if (b < 6 || b > 10 + deficit || b > 13 || (b === 12 && c > 6)) continue;
      allowedRows.push({mask, c, b, deficit});
    }
  }
  const rows = [];

  function completeCut(a) {
    counts.rowMultisets++;
    const adj = Array(14).fill(0);
    adj[0] = highS;
    for (let i = 1; i < startW; i++) {
      if (i <= a) {
        low[i] = 8;
        degree[i] = 9;
        adj[i] = 1;
      } else {
        const row = rows[i - a - 1];
        low[i] = row.c;
        degree[i] = row.b;
        adj[i] = 1 | row.mask << startW;
        for (const w of members(row.mask)) adj[startW + w] |= 1 << i;
      }
    }
    const cross = adj.slice(startW).map(popcount);
    const deficit = rows.reduce((sum, r) => sum + r.deficit, 0);
    const shortfall = cross.reduce((s, d) => s + Math.max(0, 2 - d), 0);
    const excess = 11 + cross.reduce((s, d) => s + Math.max(0, d - 2), 0);
    const raw = 5 * m + degree.slice(1, startW).reduce((s, b) => s + b, 0);
    if (raw - excess < 95 || deficit + shortfall > maximumDeficit) return;
    const optional = [];
    for (let u = startW; u < 14; u++) {
      for (let v = u + 1; v < 14; v++) {
        if (!(adj[u] & adj[v])) optional.push([u, v]);
      }
    }
    function completeEdges(index) {
      if (index === optional.length) return typeGraph();
      const [u, v] = optional[index];
      completeEdges(index + 1);
      if (adj[u] & adj[v]) return;
      adj[u] ^= 1 << v;
      adj[v] ^= 1 << u;
      completeEdges(index + 1);
      adj[u] ^= 1 << v;
      adj[v] ^= 1 << u;
    }
    function typeGraph() {
      counts.completedCuts++;
      const hDegree = adj.map(popcount);
      const supports = [];
      function collectIndependent(remaining, chosen) {
        if (!remaining) {
          const t = pop[chosen];
          const vertices = members(chosen);
          const hh = adj.map((neighbors) => pop[neighbors & chosen]);
          let totalExcess = 0;
          let totalShortage = 0;
          for (const u of members(all ^ chosen)) {
            totalExcess += Math.max(0, hh[u] - 2);
            totalShortage += Math.max(0, 2 - hh[u]);
          }
          supports.push({chosen, t, vertices, hh, totalExcess, totalShortage});
          return;
        }
        const u = firstVertex(remaining);
        remaining ^= 1 << u;
        collectIndependent(remaining, chosen);
        collectIndependent(remaining & ~adj[u], chosen | 1 << u);
      }
      collectIndependent(all, 0);
      const shapeCache = new Map();
      function requiredShapes(mark) {
        const key = mark * 14 + degree[mark];
        if (shapeCache.has(key)) return shapeCache.get(key);
        const b = degree[mark];
        const c = low[mark];
        const choices = [];
        for (let n = Math.max(9, b); n <= 13; n++) {
          const residual = n - b;
          for (const {chosen, t, vertices, hh, totalExcess, totalShortage} of supports) {
            if ((chosen & (1 << mark)) || t > n) continue;
            const oldHigh = hh[mark];
            const highLost = hDegree[mark] - oldHigh;
            if (highLost > residual) continue;
            const r = Math.max(0, c - (residual - highLost));
            if (r > n - t) continue;
            const outsideExcess = totalExcess - Math.max(0, oldHigh - 2);
            const markExcess = Math.max(0, r + oldHigh - 2);
            const total = outsideExcess + markExcess;
            const budget = 5 * n + 28 + t - r - (totalShortage - Math.max(0, 2 - oldHigh)) - floor[n];
            const required = floor[n] + total - 5 * (n - t);
            if (budget < 0 || required > 13 * t) continue;
            let minimumDeficit = 0;
            let maximumDegree = 0;
            for (const u of vertices) {
              if (u < startW) {
                minimumDeficit += 8 - low[u];
                maximumDegree += degree[u];
              } else {
                maximumDegree += 13;
              }
            }
            if (minimumDeficit > budget || maximumDegree < required) continue;
            choices.push({vertices, budget, required});
          }
        }
        shapeCache.set(key, choices);
        return choices;
      }
      function hasPossibleTerminal(mark) {
        return requiredShapes(mark).some(({vertices, budget, required}) => {
          let deficit = 0, sum = 0;
          for (const u of vertices) {
            deficit += 8 - low[u];
            sum += degree[u];
          }
          return deficit <= budget && sum >= required;
        });
      }
      function labelW(i) {
        if (i === 14) {
          counts.types++;
          if (!hasPossibleTerminal(1)) return;
          counts.leafPass++;
          for (let mark = a + 1; mark < 14; mark++) {
            if (degree[mark] >= 9 && !hasPossibleTerminal(mark)) return;
          }
          counts.survivor++;
          if (examples.length < 40)
            examples.push({a, rows: rows.map(({mask,c}) => [mask,c]), adj: [...adj], degree: [...degree], low: [...low]});
          return;
        }
        for (let c = 0; c <= 8; c++) {
          const b = c + hDegree[i];
          if (b < 6 || b > 13 || b > 18 - c || b === 12 && c > 6
            || b === 13 && !(c === 3 || c === 4)) continue;
          low[i] = c;
          degree[i] = b;
          labelW(i + 1);
        }
      }
      labelW(startW);
    }
    completeEdges(0);
  }
  function popcount(mask) { return pop[mask]; }

  function collectRows(a, first, deficit) {
    if (rows.length === sSize - a) return completeCut(a);
    for (let i = first; i < allowedRows.length; i++) {
      const row = allowedRows[i];
      if (deficit + row.deficit + sSize - a - rows.length - 1 > maximumDeficit) continue;
      rows.push(row);
      collectRows(a, i, deficit + row.deficit);
      rows.pop();
    }
  }
  for (let a = m + 2; a <= sSize; a++) collectRows(a, 0, 0);
  console.log(JSON.stringify({lowSpokes: m, counts, examples}));
  if (counts.survivor !== 0) process.exitCode = 1;
}
for (const lowSpokes of [3, 4]) search(lowSpokes);
