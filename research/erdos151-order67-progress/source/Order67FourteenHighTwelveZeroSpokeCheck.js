"use strict";

const assert = require("node:assert/strict");

const all = (1 << 14) - 1;
const p = 0;
const w = 13;
const oldHighs = all ^ (1 << p) ^ (1 << w);
const floor = [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 63, 74, 84, 95];
const pop = new Uint8Array(all + 1);
for (let mask = 1; mask <= all; ++mask) pop[mask] = pop[mask >> 1] + (mask & 1);
const positive = (n) => Math.max(0, n);

function vertices(mask) {
  const result = [];
  for (; mask; mask &= mask - 1) result.push(31 - Math.clz32(mask & -mask));
  return result;
}

function replay(alpha) {
  const rows = [];
  for (const seesW of [false, true]) {
    for (let c = 8; c >= 0; --c) {
      const b = c + 1 + Number(seesW);
      if (b >= 6 && b + c <= 17) rows.push({seesW, c});
    }
  }
  const graph = Array(14).fill(0);
  const c = Array(14).fill(0);
  graph[p] = oldHighs;
  const counts = {cuts: 0, optimistic: 0, typed: 0, surviving: 0};

  function typeGraph() {
    counts.cuts++;
    const high = graph.map((neighbors) => pop[neighbors]);
    const possibleC = [];
    for (let low = 8; low >= 0; --low) {
      const b = low + high[w];
      if (b >= 6 && b <= 12 && b + low <= 18 && (b !== 12 || low <= 4)) {
        possibleC.push(low);
      }
    }
    if (!possibleC.length) return;
    c[w] = possibleC[0];

    const supportData = [];
    function support(mask) {
      const kept = vertices(mask);
      const cross = graph.map((neighbors) => pop[neighbors & mask]);
      const omitted = vertices(all ^ mask);
      const excess = omitted.reduce((sum, v) => sum + positive(cross[v] - 2), 0);
      const short = omitted.reduce((sum, v) => sum + positive(2 - cross[v]), 0);
      return {mask, kept, cross, excess, short};
    }

    const lowSum = (chosen) => chosen.reduce((sum, v) => sum + c[v], 0);
    const oldOptions = [];
    function options(v, data = supportData) {
      const grade = c[v] + high[v];
      const result = [];
      for (const {mask, kept, cross, excess, short} of data) {
        if (mask & 1 << v) continue;
        const t = kept.length;
        const lost = high[v] - cross[v];
        const otherExcess = excess - positive(cross[v] - 2);
        const otherShortage = short - positive(2 - cross[v]);
        for (let n = Math.max(9, grade + lost, t); n <= alpha; ++n) {
          const moves = n - grade;
          if (t > high[v] + 2 * moves - lost) continue;
          const r = positive(c[v] - moves + lost);
          if (r + t > n) continue;
          const centered = positive(cross[v] + r - 2);
          const rawBase = 5 * (n - t) - otherExcess - centered;
          const kBase = 5 * n + 28 - 7 * t - r - floor[n];
          const highBare = kept.reduce((sum, x) => sum + high[x], 0);
          const required = Math.max(otherShortage - kBase, floor[n] - rawBase - highBare);
          if (lowSum(kept) >= required) result.push({mask, kept, n, r, kBase, required});
        }
      }
      return result;
    }
    const marked = [support(oldHighs)];
    if (alpha === 13) {
      const retainedChoices = [oldHighs, ...vertices(oldHighs).map((v) => oldHighs ^ (1 << v))];
      for (const retained of retainedChoices) {
        if (retained !== oldHighs) marked.push(support(retained));
        if (!(graph[w] & retained)) marked.push(support(retained | (1 << w)));
      }
    }
    oldOptions[p] = options(p, marked);
    if (!oldOptions[p].length) return;
    for (let set = oldHighs; ; set = (set - 1) & oldHighs) {
      supportData.push(support(set));
      if (!set) break;
    }
    for (let available = oldHighs ^ graph[w], set = available; ; set = (set - 1) & available) {
      supportData.push(support(set | (1 << w)));
      if (!set) break;
    }
    supportData.push(support(1 << p), support((1 << p) | (1 << w)));

    function optionsForOldMark(v) {
      oldOptions[v] ??= options(v);
      return oldOptions[v];
    }

    function canCover(considerW) {
      const choicesAtP = optionsForOldMark(p).filter(({kept, required}) => lowSum(kept) >= required);
      if (!choicesAtP.length) return false;
      const bounds = [];
      for (let v = 1; v < w + Number(considerW); ++v) {
        if (c[v] + high[v] < 7) continue;
        const choices = v === w ? options(v) : optionsForOldMark(v);
        let minimum = Infinity;
        for (const {kept, r, kBase, required} of choices) {
          const low = lowSum(kept);
          if (low >= required) minimum = Math.min(minimum, positive(r - kBase - low));
        }
        if (!Number.isFinite(minimum)) return false;
        bounds.push({v, minimum});
      }
      return choicesAtP.some(({mask, kept, n, r}) => {
        const capacity = 6 * (n - kept.length) - 2 * r + (n === 12 ? 3 : 0);
        const demand = bounds.reduce((sum, {v, minimum}) =>
          sum + positive(minimum - ((mask & 1 << v) ? 14 - n : 0)), 0);
        return demand <= capacity;
      });
    }
    if (!canCover(false)) return;
    counts.optimistic++;
    for (const low of possibleC) {
      c[w] = low;
      if (!canCover(false)) continue;
      counts.typed++;
      if (canCover(true)) counts.surviving++;
    }
  }

  function choose(v, first, deficit, lowSum) {
    if (v === w) {
      if (alpha === 12) {
        const covered = Math.min(2, pop[graph[w]]);
        if (lowSum + covered < 82 || deficit + 2 - covered > 16) return;
      }
      typeGraph();
      return;
    }
    for (let i = first; i < rows.length; ++i) {
      const row = rows[i];
      const nextDeficit = deficit + 8 - row.c;
      if (nextDeficit > (alpha === 12 ? 16 : 24)) continue;
      graph[v] = (1 << p) | (row.seesW ? 1 << w : 0);
      if (row.seesW) graph[w] ^= 1 << v;
      c[v] = row.c;
      choose(v + 1, i, nextDeficit, lowSum + row.c);
      if (row.seesW) graph[w] ^= 1 << v;
    }
  }

  choose(1, 0, 0, 0);
  console.log(JSON.stringify({alpha, counts}));
  assert.deepEqual([counts.optimistic, counts.typed, counts.surviving], [12, 13, 0]);
}

const orders = process.argv.slice(2).map(Number);
for (const alpha of orders.length ? orders : [12, 13]) {
  assert.ok(alpha === 12 || alpha === 13);
  replay(alpha);
}
