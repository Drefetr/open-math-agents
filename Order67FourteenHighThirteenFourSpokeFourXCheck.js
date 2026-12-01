"use strict";

const assert = require("node:assert/strict");
const bit = v => 1 << v;
const all = bit(14) - 1;
const floor = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95};
const count = new Uint8Array(all + 1);
for (let m = 1; m <= all; m++) count[m] = count[m >> 1] + (m & 1);
const ids = m => Array.from({length: 14}, (_, v) => v).filter(v => m & bit(v));
const sMask = 254, wMask = all ^ sMask ^ 1, xMask = 15 << 8;
const nonnegative = x => Math.max(x, 0);
const stats = {wGraphs: 0, skeletons: 0, optimistic: 0, labels: 0, global: 0};
const partitions = Array.from({length: 3}, () => ({labels: 0, minIncidence: Infinity}));
const wEdges = [];
for (let i = 0; i < 6; i++) for (let j = i + 1; j < 6; j++) wEdges.push([i, j]);

function* permutations(vertices) {
  if (!vertices.length) yield [];
  for (const v of vertices) for (const p of permutations(vertices.filter(w => w !== v))) yield [v, ...p];
}
const relabelings = [...permutations([0, 1, 2, 3])].flatMap(p => [[...p, 4, 5], [...p, 5, 4]]);
function wCanonical(adjacency, encoding) {
  return relabelings.every(p => wEdges.reduce((mask, [v, w], i) =>
    mask | ((adjacency[p[v]] & bit(p[w])) ? bit(i) : 0), 0) >= encoding);
}
function independent(adjacency, m) {
  return ids(m).every(i => !(adjacency[i] & m));
}

function* skeletons() {
  for (let encoded = 0; encoded < bit(15); encoded++) {
    const wAdj = Array(6).fill(0);
    for (const [i, [v, w]] of wEdges.entries()) {
      if (encoded & bit(i)) { wAdj[v] |= bit(w); wAdj[w] |= bit(v); }
    }
    if (wAdj.some((a, i) => i < 4 && count[a] > 2) ||
        wEdges.some(([v, w]) => (wAdj[v] & bit(w)) && (wAdj[v] & wAdj[w]))) continue;
    const wSupports = wAdj.slice(0, 4).map((a, x) => {
      return [0, 1, 2, 3, 4, 5].filter(v => v !== x && !(a & bit(v)) && independent(wAdj, 63 ^ bit(x) ^ bit(v)));
    });
    if (wSupports.some(list => !list.length) || !wCanonical(wAdj, encoded)) continue;
    stats.wGraphs++;
    const oldNeeds = wAdj.slice(0, 4).map(a => 2 - count[a]);
    const oldRows = Array.from({length: 64}, (_, m) => m).filter(m => independent(wAdj, m));
    const seen = new Set();
    for (const omitted of wSupports[0]) {
      const sAllow = bit(0) | bit(omitted);
      const possibilities = oldRows.filter(m => !(m & ~sAllow));
      for (const m0 of possibilities) for (const m1 of possibilities) {
        if (m0 > m1 || Number(Boolean(m0 & 1)) + Number(Boolean(m1 & 1)) !== oldNeeds[0]) continue;
        const remain = oldNeeds.map((n, x) => n - Number(Boolean(m0 & bit(x))) - Number(Boolean(m1 & bit(x))));
        if (remain.some(n => n < 0)) continue;
        function* finish(rows, start) {
          if (rows.length === 7) {
            if (remain.some(Boolean)) return;
            const sorted = rows.slice().sort((a, b) => a - b);
            const key = sorted.join(",");
            if (seen.has(key)) return;
            seen.add(key);
            const degrees = wAdj.map((a, w) => count[a] + sorted.filter(r => r & bit(w)).length);
            const cMax = degrees.map((h, w) => w < 4 ? 8 : Math.min(8, 11 - h, (17 - h) >> 1));
            const wGrade = degrees.map((h, w) => h + cMax[w]);
            const supported = wSupports.every((opts, x) => opts.some(y => {
              const choices = sorted.filter(row => !(row & ~(bit(x) | bit(y))));
              const sumW = wGrade.reduce((s, b, w) => s + (w === x || w === y ? 0 : b), 0);
              return choices.length >= 2 && sumW + 18
                + Number(count[choices.at(-1)] === 2) + Number(count[choices.at(-2)] === 2) >= 60;
            }));
            if (!supported) return;
            const adj = [sMask, ...sorted.map(r => 1 | (r << 8)), ...wAdj.map(a => a << 8)];
            for (const [i, row] of sorted.entries()) for (let w = 0; w < 6; w++) {
              if (row & bit(w)) adj[8 + w] |= bit(1 + i);
            }
            yield adj;
            return;
          }
          if (remain.some(n => n > 7 - rows.length)) return;
          for (let ri = start; ri < oldRows.length; ri++) {
            const row = oldRows[ri];
            if (remain.some((n, i) => !n && (row & bit(i)))) continue;
            for (let x = 0; x < 4; x++) if (row & bit(x)) remain[x]--;
            yield* finish([...rows, row], ri);
            for (let x = 0; x < 4; x++) if (row & bit(x)) remain[x]++;
          }
        }
        yield* finish([m0, m1], 0);
      }
    }
  }
}

function screen(adj) {
  stats.skeletons++;
  const h = adj.map(a => count[a]);
  const isX = v => Boolean(xMask & bit(v));
  function domain(v) {
    if (v === 0) return [4];
    if (isX(v)) return [8];
    return Array.from({length: 9}, (_, i) => 8 - i).filter(c => {
      const b = h[v] + c;
      return b >= 6 && b <= 11 && b + c <= 17 && (b !== 11 || c >= 4);
    });
  }
  const domains = adj.map((_, v) => domain(v));
  if (domains.some(list => !list.length)) return;
  const support = [], xSupport = Array.from({length: 14}, () => []);
  for (let mask = 0; mask <= all; mask++) {
    if (count[mask] > 11 || !independent(adj, mask)) continue;
    const chosen = ids(mask), omitted = ids(all ^ mask);
    const hh = adj.map(a => count[a & mask]);
    const row = {mask, chosen, hh, t: chosen.length,
      excess: omitted.reduce((s, v) => s + nonnegative(hh[v] - 2), 0),
      shortage: omitted.reduce((s, v) => s + nonnegative(2 - hh[v]), 0)};
    support.push(row);
    if (!(mask & 1) && count[mask & wMask] === 4 && row.t === 6) {
      for (let v = 8; v < 12; v++) if (!(mask & bit(v)) && hh[v] === 2) xSupport[v].push(row);
    }
  }
  if (xSupport.slice(8, 12).some(list => !list.length)) return;

  function options(v, c, cv, first) {
    const ways = [], b = h[v] + cv;
    for (const {mask, chosen, hh, t, excess, shortage} of isX(v) ? xSupport[v] : support) {
      if (mask & bit(v)) continue;
      const lost = h[v] - hh[v];
      let sum = 0, deficit = 0, ordinary = 0;
      for (const w of chosen) {
        sum += h[w] + c[w];
        deficit += 8 - c[w];
        if (isX(w)) ordinary += 4;
      }
      for (let n = isX(v) ? 12 : Math.max(9, b + lost, t); n <= (isX(v) ? 12 : 13); n++) {
        const moves = n - b;
        if (t > h[v] + 2 * moves - lost) continue;
        const r = nonnegative(cv - moves + lost);
        if (r + t > n) continue;
        const extra = excess - nonnegative(hh[v] - 2) + nonnegative(hh[v] + r - 2);
        const raw = sum + 5 * (n - t);
        if (raw - extra < floor[n] || ordinary + extra > 17 * n - 134) continue;
        const budget = 5 * n + 28 + t - r - deficit - floor[n];
        const rest = budget - shortage + nonnegative(2 - hh[v]);
        if (rest < 0) continue;
        if (first) return true;
        const bSlack = raw - extra - floor[n];
        const offShort = shortage - nonnegative(2 - hh[v]);
        ways.push({n, mask, t, r, f: nonnegative(r - Math.min(budget, bSlack + offShort)), bSlack, ordinary});
      }
    }
    return first ? false : ways;
  }
  function propagate(ds) {
    let changed = true;
    while (changed) {
      changed = false;
      const upper = ds.map(d => d[0]);
      for (const v of [8, 9, 10, 11, 0, 12, 13, 1, 2, 3, 4, 5, 6, 7]) {
        const keep = ds[v].filter(c => h[v] + c < 7 || options(v, upper, c, true));
        if (!keep.length) return false;
        if (keep.length !== ds[v].length) { ds[v] = keep; changed = true; }
      }
    }
    return true;
  }
  if (!propagate(domains)) return;
  stats.optimistic++;

  function evaluate(c) {
    stats.labels++;
    const domains = c.map((cv, v) => h[v] + cv < 7 ? null : options(v, c, cv, false));
    if (domains.some(d => d && !d.length)) return;
    const required = domains.map(d => d ? Math.min(...d.map(o => o.f)) : 0);
    const incidence = c.reduce((a, b) => a + b, 0) + 4 * required.reduce((a, b) => a + b, 0);
    const part = partitions[Number(h[12] + c[12] === 11) + Number(h[13] + c[13] === 11)];
    part.labels++;
    part.minIncidence = Math.min(part.minIncidence, incidence);
    if (incidence > 265) return;
    stats.global++;
  }
  function complete(ds) {
    if (!propagate(ds)) return;
    let next = -1;
    for (let v = 0; v < 14; v++) if (ds[v].length > 1 && (next < 0 || ds[v].length < ds[next].length)) next = v;
    if (next < 0) { evaluate(ds.map(d => d[0])); return; }
    for (const c of ds[next]) { const pin = ds.slice(); pin[next] = [c]; complete(pin); }
  }
  complete(domains);
}

for (const graph of skeletons()) screen(graph);
console.log(JSON.stringify({stats, partitions}));
assert.deepEqual(stats, {wGraphs: 12, skeletons: 516, optimistic: 15, labels: 129, global: 0});
assert.deepEqual(partitions, [
  {labels: 129, minIncidence: 304},
  {labels: 0, minIncidence: Infinity},
  {labels: 0, minIncidence: Infinity},
]);
