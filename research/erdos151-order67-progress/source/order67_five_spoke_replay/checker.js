"use strict";

const bit = vertex => 1 << vertex;
const all = bit(14) - 1;
const floor = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95};
const pop = new Uint8Array(all + 1);
for (let mask = 1; mask <= all; mask++) pop[mask] = pop[mask >> 1] + (mask & 1);

const p = 0;
const mark = 1;
const old = [2, 3, 4, 5, 6];
const positive = n => Math.max(0, n);
const vertices = mask => {
  const out = [];
  while (mask) {
    const low = mask & -mask;
    out.push(31 - Math.clz32(low));
    mask ^= low;
  }
  return out;
};

function edge(adj, a, b) {
  adj[a] |= bit(b);
  adj[b] |= bit(a);
}

function* completions(adj, extras, i = 0) {
  if (i === extras.length) {
    yield adj.slice();
    return;
  }
  yield* completions(adj, extras, i + 1);
  const [a, b] = extras[i];
  if (adj[a] & adj[b]) return;
  edge(adj, a, b);
  yield* completions(adj, extras, i + 1);
  adj[a] ^= bit(b);
  adj[b] ^= bit(a);
}

function* independent(adj, available = all, chosen = 0) {
  if (!available) {
    yield chosen;
    return;
  }
  const low = available & -available;
  const v = 31 - Math.clz32(low);
  const rest = available ^ low;
  yield* independent(adj, rest, chosen);
  yield* independent(adj, rest & ~adj[v], chosen | low);
}

function stats() {
  return {cuts: 0, graphs: 0, optimistic: 0, labels: 0, probes: 0, incidence: 0, cover: 0,
    minIncidence: Infinity, minCover: Infinity};
}

function screen(adj, cfg, totals) {
  totals.graphs++;
  const {chosenW, omitted, markC, markF, markR, ambient, forbidPY,
    extraFixed = [], noOldC = false, onSurvivor} = cfg;
  const h = adj.map(row => pop[row]);
  const fixed = new Map([[p, 5], [mark, markC], ...extraFixed,
    ...chosenW.map((v, i) => [v, cfg.c[i]])]);
  const markSupport = cfg.markSupport ?? chosenW.reduce((mask, v) => mask | bit(v), bit(p));
  const isX = (v, c) => h[v] === 2 && c === 8;
  const isY = (v, c) => h[v] === 4 && c === 7;
  const isP = (v, c) => h[v] === 6 && c === 5;
  const cost = (v, c) => {
    const pure = ambient === 18 ? isX(v, c) || isY(v, c) :
      (h[v] === 1 && c === 8) || (h[v] === 3 && c === 7) || (h[v] === 5 && c === 6);
    return pure ? 14 - h[v] - c : 0;
  };
  const fixedPure = [...fixed].filter(([v,c]) => cost(v,c)).reduce((mask, [v]) => mask | bit(v), 0);
  const fixedY = [...fixed].filter(([v,c]) => isY(v,c)).reduce((mask, [v]) => mask | bit(v), 0);
  const domains = h.map((degree, v) => {
    if (fixed.has(v)) return [fixed.get(v)];
    return Array.from({length: 9}, (_, i) => 8 - i).filter(c => {
      const b = degree + c;
      return b >= 6 && b <= 11 && b + c <= ambient && (b !== 11 || c >= 5)
        && !(forbidPY && (old.includes(v) && isY(v,c) || isP(v,c) && (adj[v] & fixedY)))
        && !(noOldC && old.includes(v) && b === 11 && c === 6);
    });
  });
  if (domains.some(d => !d.length)) return;

  const rows = Array.from(independent(adj), mask => {
    const chosen = vertices(mask);
    const out = vertices(all ^ mask);
    const hh = adj.map(a => pop[a & mask]);
    return {mask, chosen, t: chosen.length, hh,
      excess: out.reduce((sum, v) => sum + positive(hh[v] - 2), 0),
      shortage: out.reduce((sum, v) => sum + positive(2 - hh[v]), 0)};
  });
  function probe(v, c, cv, optimistic) {
    const b = cv + h[v];
    if (b < 7) return 0;
    if (v === mark) return markF;
    const x = isX(v, cv), y = isY(v, cv), special = x || y;
    const intrinsic = y ? 4 : x ? 2 : 0;
    let f = Infinity;
    for (const {mask, chosen, t, hh, excess, shortage} of rows) {
      if (mask & bit(v)) continue;
      const lost = h[v] - hh[v];
      if (special && lost) continue;
      let grade = 0, delta = 0, ordinary = 0;
      for (const a of chosen) {
        grade += h[a] + c[a];
        delta += 8 - c[a];
        if (!optimistic || (fixedPure & bit(a))) ordinary += cost(a, c[a]);
      }
      const offExcess = excess - positive(hh[v] - 2);
      const offShort = shortage - positive(2 - hh[v]);
      for (let n = Math.max(special ? 12 : 9, b + lost, t); n <= 13; n++) {
        const moves = n - b;
        if (t > h[v] + 2 * moves - lost) continue;
        const r = positive(cv - moves + lost);
        if (r + t > n) continue;
        if (special && n === 12 && (t !== 6 || r !== 6)) continue;
        if (special && n === 13 && (t > 8 || r < 5 || y && (t !== 8 || r !== 5))) continue;
        const ex = offExcess + positive(hh[v] + r - 2);
        const rawSlack = Math.min(grade + 5 * (n - t) - ex - floor[n], 17 * n - 134 - ordinary - ex);
        const cap = 5 * n + 28 + t - r - delta - floor[n];
        if (rawSlack < 0 || offShort > cap) continue;
        f = Math.min(f, Math.max(intrinsic, r - Math.min(cap, rawSlack + offShort)));
        if (optimistic || f === intrinsic) return f;
      }
    }
    return f;
  }

  function propagate(ds) {
    let changed = true;
    while (changed) {
      changed = false;
      const upper = ds.map(d => d[0]);
      for (const v of [...chosenW, p, ...old, ...omitted]) {
        const keep = ds[v].filter(c => Number.isFinite(probe(v, upper, c, true)));
        if (!keep.length) return false;
        if (keep.length !== ds[v].length) {
          ds[v] = keep;
          changed = true;
        }
      }
    }
    return true;
  }
  if (!propagate(domains)) return;
  totals.optimistic++;
  function assign(ds) {
    if (!propagate(ds)) return;
    const v = ds.findIndex(d => d.length > 1);
    if (v >= 0) {
      for (const c of ds[v]) {
        const next = ds.slice();
        next[v] = [c];
        assign(next);
      }
      return;
    }
    totals.labels++;
    const c = ds.map(d => d[0]);
    if (forbidPY && c.some((cv, y) => isY(y, cv) && vertices(adj[y]).some(w => isP(w, c[w])))) return;
    const f = c.map((cv, i) => probe(i, c, cv, false));
    if (f.some(value => !Number.isFinite(value))) return;
    totals.probes++;
    const incidence = c.reduce((sum, cv) => sum + cv, 0) + 4 * f.reduce((sum, v) => sum + v, 0);
    totals.minIncidence = Math.min(totals.minIncidence, incidence);
    if (incidence > 265) return;
    totals.incidence++;
    const cover = f.reduce((sum, value, i) => i === mark ? sum :
      sum + positive(value - 2 * Number(Boolean(markSupport & bit(i)))), 0);
    totals.minCover = Math.min(totals.minCover, cover);
    if (cover <= 5 * (12 - pop[markSupport]) - markR + 3) {
      totals.cover++;
      onSurvivor?.({adj, c, markSupport});
    }
  }
  assign(domains);
}

function* profileSkeletons(profile, markRow, shortageCap, totals) {
  const {h, c, ell} = profile;
  const chosenW = h.map((_, i) => 7 + i);
  const omitted = Array.from({length: 7 - h.length}, (_, i) => 7 + h.length + i);
  const rowVertices = [...old, ...omitted];
  const sizes = rowVertices.map((_, i) => i < old.length ? 1 : 2);
  const masks = Array.from({length: h.length + 1}, (_, n) =>
    Array.from({length: bit(h.length)}, (_, mask) => mask).filter(mask => pop[mask] === n));
  const sameType = (a, b) => h[a] === h[b] && c[a] === c[b];
  const target = h.reduce((sum, degree) => sum + degree, 0) - markRow;

  function* rowSizes(i, remain, shortage, excess) {
    if (i === sizes.length) {
      if (!remain) yield sizes.slice();
      return;
    }
    const base = i < old.length ? 1 : 2;
    for (let n = Math.max(base - shortage, i === 0 || i === old.length ? 0 : sizes[i - 1]);
      n <= Math.min(h.length, base + excess); n++) {
      if (n > remain) continue;
      sizes[i] = n;
      yield* rowSizes(i + 1, remain - n, shortage - positive(base - n), excess - positive(n - base));
    }
  }

  for (const sizes of rowSizes(0, target, shortageCap, ell)) for (const marked of masks[markRow]) {
    const members = vertices(marked);
    if (members.some(v => !h[v] || Array.from({length: v}, (_, u) => u).some(u =>
      sameType(u, v) && !(marked & bit(u))))) continue;
    const need = h.slice();
    const prefix = h.map(() => 0);
    const rowMasks = [];
    const adj = Array(14).fill(0);
    for (const s of [mark, ...old]) edge(adj, p, s);
    for (const i of members) {
      need[i]--;
      prefix[i] = 1;
      edge(adj, mark, chosenW[i]);
    }

    function* finishRows(i) {
      if (i === sizes.length) {
        if (need.some(Boolean)) return;
        totals.cuts++;
        const extras = old.flatMap(s => omitted.map(w => [s, w]).filter(([a, b]) => !(adj[a] & adj[b])));
        if (omitted.length === 2) extras.push(omitted);
        yield* completions(adj, extras);
        return;
      }
      const lo = i > 0 && i !== old.length && sizes[i] === sizes[i - 1] ? rowMasks[i - 1] : 0;
      const s = rowVertices[i];
      for (const row of masks[sizes[i]]) {
        if (row < lo) continue;
        const members = vertices(row);
        if (members.some(v => need[v] === 0 || Array.from({length: v}, (_, u) => u).some(u =>
          !(row & bit(u)) && sameType(u, v) && prefix[u] === prefix[v]))) continue;
        rowMasks[i] = row;
        for (const v of members) {
          need[v]--;
          prefix[v] |= bit(i + 1);
          edge(adj, s, chosenW[v]);
        }
        yield* finishRows(i + 1);
        for (const v of members) {
          need[v]++;
          prefix[v] ^= bit(i + 1);
          adj[s] ^= bit(chosenW[v]);
          adj[chosenW[v]] ^= bit(s);
        }
      }
    }
    yield* finishRows(0);
  }
}

module.exports = {bit, pop, vertices, edge, completions, p, mark, old, stats, screen, profileSkeletons};
