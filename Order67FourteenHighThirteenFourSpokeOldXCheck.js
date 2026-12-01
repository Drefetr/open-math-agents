"use strict";

const assert = require('node:assert/strict');

const bit = v => 1 << v;
const all = bit(14) - 1;
const floor = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95};
const count = new Uint8Array(all + 1);
for (let mask = 1; mask <= all; ++mask) count[mask] = count[mask >> 1] + (mask & 1);
const ids = mask => Array.from({length: 14}, (_, i) => i).filter(i => mask & bit(i));
const old = [1, 2, 3, 4, 5, 6, 7];
const chosenW = [8, 9, 10, 11, 12];
const centerW = 13;
const nonnegative = x => Math.max(0, x);
const stats = {
  graphs: 0, feasibleGraphs: 0, labels: 0, oldX: 0, probes: 0,
  globalCoverage: 0, rootCoverage: 0, survivors: 0, minimumIncidence: Infinity,
};
const survivors = [];

function* skeletons() {
  for (const [leaves, centerMask] of [
    [[2, 2, 2, 2, 1], 3],
    [[2, 2, 2, 2, 1], 17],
    [[2, 2, 2, 2, 2], 3],
    [[2, 2, 2, 2, 2], 7],
  ]) {
    const sizes = leaves.map((h, i) => h - Number(Boolean(centerMask & bit(i))));
    const total = sizes.reduce((a, b) => a + b, 0);
    const possibleDouble = total === 7 ? [0] : Array.from({length: 32}, (_, i) => i)
      .filter(m => count[m] === 2 && ids(m).every(i => sizes[i] > 0));
    for (const double of possibleDouble) {
      const rowMasks = sizes.flatMap((n, i) =>
        Array(n - Number(Boolean(double & bit(i)))).fill(bit(i)));
      if (double) rowMasks.push(double);
      const possibleCenterOld = rowMasks.reduce((mask, row, i) =>
        mask | (row & centerMask ? 0 : bit(i)), 0);
      for (let extra = possibleCenterOld; ; extra = (extra - 1) & possibleCenterOld) {
        const adj = Array(14).fill(0);
        function edge(u, v) { adj[u] |= bit(v); adj[v] |= bit(u); }
        for (const v of old) {
          edge(0, v);
          for (const i of ids(rowMasks[v - 1])) edge(v, chosenW[i]);
          if (extra & bit(v - 1)) edge(v, centerW);
        }
        for (const i of ids(centerMask)) edge(chosenW[i], centerW);
        yield adj;
        if (!extra) break;
      }
    }
  }
}

function screen(adj) {
  stats.graphs++;
  const h = adj.map(a => count[a]);
  function domain(v) {
    if (v === 0) return [4];
    if (chosenW.includes(v)) return [8];
    return Array.from({length: 9}, (_, i) => 8 - i).filter(c => {
      const b = c + h[v];
      return b >= 6 && b <= (old.includes(v) ? 10 : 11) && b + c <= 18
        && (b !== 11 || c >= 3);
    });
  }
  const domains = adj.map((_, v) => domain(v));
  if (domains.some(ds => !ds.length) || !old.some(v => h[v] === 2 && domains[v].includes(8))) return;
  const support = [];
  for (let mask = 0; mask <= all; ++mask) {
    const chosen = ids(mask);
    if (chosen.some(v => adj[v] & mask)) continue;
    const hh = adj.map(a => count[a & mask]);
    const omitted = ids(all ^ mask);
    support.push({
      mask, chosen, hh, t: chosen.length,
      excess: omitted.reduce((s, v) => s + nonnegative(hh[v] - 2), 0),
      shortage: omitted.reduce((s, v) => s + nonnegative(2 - hh[v]), 0),
    });
  }
  const originalX = v => old.includes(v) && h[v] === 2;
  const fixedPure = v => chosenW.includes(v) && h[v] === 2;
  function kind(v, c) {
    const b = h[v] + c;
    if (b === 10 && c === 8) return "X";
    if (b === 11 && c === 7) return "Y";
    return "";
  }

  function* options(v, c, trial, typed = false) {
    const b = h[v] + trial;
    const type = kind(v, trial);
    for (const row of support) {
      if (row.mask & bit(v)) continue;
      const {mask, t, hh, excess, shortage, chosen} = row;
      const lost = h[v] - hh[v];
      if (type && lost) continue;
      let sum = 0, deficit = 0, ordinary = 0;
      for (const w of chosen) {
        sum += h[w] + c[w];
        deficit += 8 - c[w];
        if (fixedPure(w) || typed && kind(w, c[w])) ordinary += 14 - h[w] - c[w];
      }
      for (let n = Math.max(type ? 12 : 9, b + lost, t); n <= 13; ++n) {
        const moves = n - b;
        if (t > h[v] + 2 * moves - lost) continue;
        const r = nonnegative(trial - moves + lost);
        if (r + t > n) continue;
        if (type && n === 12 && (t !== 6 || r !== 6)) continue;
        if (type && n === 13 && (r < 5 || t > 8 || type === "Y" && t !== 8)) continue;
        if (originalX(v) && type === "X"
            && (n !== 12 || mask !== chosenW.reduce((m, w) => m | bit(w), 1))) continue;
        const extra = excess - nonnegative(hh[v] - 2) + nonnegative(hh[v] + r - 2);
        if (sum + 5 * (n - t) - extra < floor[n] || ordinary + extra > 17 * n - 134) continue;
        const budget = 5 * n + 28 + t - r - deficit - floor[n];
        if (shortage - nonnegative(2 - hh[v]) > budget) continue;
        yield {n, mask, t, r, f: nonnegative(r - budget)};
      }
    }
  }
  function propagate(ds) {
    let changed = true;
    while (changed) {
      changed = false;
      const upper = ds.map(domain => domain[0]);
      for (let v = 0; v < 14; ++v) {
        const keep = ds[v].filter(c => h[v] + c < 7 || !options(v, upper, c).next().done);
        if (!keep.length) return false;
        if (keep.length !== ds[v].length) {
          ds[v] = keep;
          changed = true;
        }
      }
      if (!old.some(v => originalX(v) && ds[v].includes(8))) return false;
    }
    return true;
  }
  if (!propagate(domains)) return;
  stats.feasibleGraphs++;

  function evaluate(c) {
    stats.labels++;
    if (!old.some(v => originalX(v) && c[v] === 8)) return;
    stats.oldX++;
    const roots = [...options(0, c, 4, true)];
    if (!roots.length) return;
    const required = Array(14).fill(0);
    for (let v = 1; v < 14; ++v) {
      if (h[v] + c[v] < 7) continue;
      let f = Infinity;
      for (const option of options(v, c, c[v], true)) {
        f = Math.min(f, option.f);
        if (!f) break;
      }
      if (!Number.isFinite(f)) return;
      if (kind(v, c[v]) === "Y") f = Math.max(f, 4);
      if (kind(v, c[v]) === "X") f = Math.max(f, old.includes(v) ? 6 : 2);
      required[v] = f;
    }
    stats.probes++;
    const sumC = c.reduce((a, b) => a + b, 0);
    const sumF = required.reduce((a, b) => a + b, 0);
    stats.minimumIncidence = Math.min(stats.minimumIncidence, sumC + 4 * sumF);
    if (sumC + 4 * sumF > 265) return;
    stats.globalCoverage++;
    const feasibleRoots = roots.filter(({mask, n, r, t}) => {
      const demand = required.reduce((s, f, v) => s + nonnegative(f - ((mask >> v & 1) ? 14 - n : 0)), 0);
      const capacity = 5 * (n - t) - r + (n === 11 ? 8 : n === 12 ? 3 : 0);
      return demand <= capacity;
    });
    if (!feasibleRoots.length) return;
    stats.rootCoverage++;
    survivors.push({adj, c, required, roots: feasibleRoots});
  }
  function enumerate(ds) {
    if (!propagate(ds)) return;
    let next = -1;
    for (let v = 0; v < 14; ++v) {
      if (ds[v].length > 1 && (next < 0 || ds[v].length < ds[next].length)) next = v;
    }
    if (next < 0) { evaluate(ds.map(domain => domain[0])); return; }
    for (const c of ds[next]) {
      const assignment = ds.slice();
      assignment[next] = [c];
      enumerate(assignment);
    }
  }
  enumerate(domains);
}

for (const graph of skeletons()) screen(graph);
stats.survivors = survivors.length;
console.log(JSON.stringify(stats));
assert.deepEqual(stats, {
  graphs: 464, feasibleGraphs: 14, labels: 22, oldX: 22, probes: 22,
  globalCoverage: 0, rootCoverage: 0, survivors: 0, minimumIncidence: 331,
});
