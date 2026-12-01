"use strict";

const assert = require("node:assert/strict");
const pop = new Uint8Array(1 << 14);
for (let mask = 1; mask < pop.length; ++mask) pop[mask] = pop[mask >>> 1] + (mask & 1);
const bit = (v) => 1 << v;
const all = (1 << 14) - 1;
const old = 126;
const pools = [Array.from({length: 6}, (_, i) => i + 1), [7, 8]];
const outside = [9, 10, 11, 12, 13];
const alternate = [7, 8, ...outside];
const floor = [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 63, 74, 84, 95];
const indices = (mask) => {
  const result = [];
  while (mask) {
    const v = 31 - Math.clz32(mask & -mask);
    result.push(v);
    mask ^= bit(v);
  }
  return result;
};
const graph = Array(14).fill(0);
const c = Array(14).fill(0);
const h = Array(14).fill(0);
const types = Array(14).fill(null);
const caps = new Map();
for (let degree = 0; degree <= 13; ++degree) {
  const domain = [];
  for (let spokes = Math.min(8, 12 - degree, Math.floor((18 - degree) / 2)); spokes >= 0; --spokes) {
    const grade = spokes + degree;
    if (grade >= 6 && (grade !== 12 || spokes <= 6)) domain.push(spokes);
  }
  caps.set(degree, domain);
}
const stats = {typeProfiles: 0, cuts: 0, completeGraphs: 0, oldSpokeTests: 0, typedGraphs: 0, allProbes: 0};
const tally = new Map();
const survivors = [];

function markCase(mark, mask, n, r, rawTotalHigh, shortage, degree) {
  const chosen = indices(mask);
  const oldHigh = pop[graph[mark] & mask];
  let excess = Math.max(0, r + oldHigh - 2);
  for (const u of indices(all ^ mask ^ bit(mark))) excess += Math.max(0, pop[graph[u] & mask] - 2);
  const budget = 5 * n + 28 + chosen.length - r - shortage - floor[n];
  const requiredC = Math.max(8 * chosen.length - budget, floor[n] + excess - 5 * (n - chosen.length) - rawTotalHigh);
  if (chosen.reduce((sum, v) => sum + c[v], 0) < requiredC) return null;
  return {mask, n, chosen, r, requiredC};
}

function oldSpokeOptions(s) {
  // p and all the other old high spouses are retained in either X/Y terminal.
  const result = [];
  for (let pattern = 0; pattern < 128; ++pattern) {
    const count = pop[pattern];
    if (count !== 5 && (count !== 3 || c[s] !== 8)) continue;
    const n = count === 3 ? 11 : 12;
    const r = n === 11 ? 7 : 6;
    const mask = 1 | (pattern << 7);
    if (graph[s] & ~mask) continue;
    const chosen = indices(mask);
    if (chosen.some((v) => graph[v] & mask)) continue;
    const rawTotalHigh = chosen.reduce((sum, v) => sum + h[v], 0);
    let shortage = 0;
    for (const v of indices(all ^ mask ^ bit(s))) shortage += Math.max(0, 2 - pop[graph[v] & mask]);
    const option = markCase(s, mask, n, r, rawTotalHigh, shortage);
    if (option) result.push(option);
  }
  return result;
}

function allGenericProbes() {
  const marked = indices(all ^ 1).filter((v) => h[v] + c[v] >= 9);
  const pending = new Set(marked);
  function check(mask) {
    const chosen = indices(mask);
    const t = chosen.length;
    const bareSum = chosen.reduce((sum, v) => sum + h[v] + c[v], 0);
    const deficit = chosen.reduce((sum, v) => sum + 8 - c[v], 0);
    const omitted = indices(all ^ mask);
    const hh = graph.map((neighbors) => pop[neighbors & mask]);
    const outsideShortage = omitted.reduce((sum, v) => sum + Math.max(0, 2 - hh[v]), 0);
    const outsideExcess = omitted.reduce((sum, v) => sum + Math.max(0, hh[v] - 2), 0);
    for (const v of pending) {
      if (mask & bit(v)) continue;
      const b = h[v] + c[v];
      const lost = h[v] - hh[v];
      const shortage = outsideShortage - Math.max(0, 2 - hh[v]);
      const excess = outsideExcess - Math.max(0, hh[v] - 2);
      for (let n = Math.max(9, b + lost, t); n <= 13; ++n) {
        const moves = n - b;
        if (t > h[v] + 2 * moves - lost) continue;
        const r = Math.max(0, c[v] - moves + lost);
        if (r + t > n) continue;
        if (deficit + shortage > 5 * n + 28 + t - r - floor[n]) continue;
        if (bareSum + 5 * (n - t) - excess - Math.max(0, hh[v] + r - 2) < floor[n]) continue;
        pending.delete(v);
        break;
      }
    }
  }
  function sets(remaining, mask) {
    if (!pending.size) return;
    if (!remaining) { check(mask); return; }
    const v = remaining & -remaining;
    remaining ^= v;
    sets(remaining, mask);
    sets(remaining & ~graph[31 - Math.clz32(v)], mask | v);
  }
  sets(all, 0);
  return !pending.size;
}

function typedGraph(delta, lambda) {
  stats.completeGraphs++;
  const domains = [];
  for (const w of outside) {
    h[w] = pop[graph[w]];
    const domain = caps.get(h[w]);
    if (!domain.length) return;
    domains.push({w, domain});
    c[w] = domain[0];
  }
  // Check each selected X/Y that is bare to p. Initially every W uses its largest allowed c.
  const lists = [];
  for (const s of pools[0]) {
    const grade = h[s] + c[s];
    if (!(c[s] === 8 && grade === 10) && !(c[s] === 7 && grade === 11)) continue;
    const options = oldSpokeOptions(s);
    if (!options.length) return;
    lists.push(options);
  }
  stats.oldSpokeTests++;
  const order = domains.sort((a,b) => a.domain.length - b.domain.length);
  function assign(i) {
    if (!lists.every((options) => options.some(({chosen, requiredC}) => chosen.reduce((sum, x) => sum + c[x], 0) >= requiredC))) return;
    if (i === order.length) {
      stats.typedGraphs++;
      if (!allGenericProbes()) return;
      stats.allProbes++;
      const key = `${delta},${lambda}`;
      tally.set(key, (tally.get(key) || 0) + 1);
      survivors.push({delta, lambda, graph: [...graph], c: [...c], h: [...h]});
      return;
    }
    const {w, domain} = order[i];
    for (const cw of domain) {
      c[w] = cw;
      assign(i + 1);
    }
    c[w] = domain[0];
  }
  assign(0);
}

function completeEdges(delta, lambda) {
  stats.cuts++;
  const optional = [];
  for (const u of outside) for (const v of outside) if (u < v && !(graph[u] & graph[v])) optional.push([u,v]);
  function choose(index) {
    if (index === optional.length) { typedGraph(delta, lambda); return; }
    choose(index + 1);
    const [u,v] = optional[index];
    if (graph[u] & graph[v]) return;
    graph[u] |= bit(v);
    graph[v] |= bit(u);
    choose(index + 1);
    graph[u] ^= bit(v);
    graph[v] ^= bit(u);
  }
  choose(0);
}

function chooseCut(delta, lambda) {
  stats.typeProfiles++;
  const column = Array(5).fill(0);
  const previous = Array(5).fill(0);
  const row = Array(9).fill(0);
  const maxColumn = 3 + delta - lambda;
  const rowSize = pools.flat().map((v) => h[v] - (v < 7 ? 1 : 0));
  const suffix = Array(9).fill(0);
  for (let i = 7; i >= 0; --i) suffix[i] = suffix[i + 1] + rowSize[i];
  function choose(i) {
    const shortage = column.reduce((sum, d) => sum + Math.max(0, 2 - d), 0);
    if (shortage > 1 - delta + suffix[i]) return;
    if (i === 8) { completeEdges(delta, lambda); return; }
    const v = i + 1;
    const sameType = v !== 1 && v !== 7 && types[v] === types[v - 1];
    for (let pattern = sameType ? row[v - 1] : 0; pattern < 32; ++pattern) {
      if (pop[pattern] !== rowSize[i]) continue;
      let canonical = true;
      for (let a = 0; canonical && a < 5; ++a) {
        if (!(pattern & bit(a))) continue;
        if (column[a] >= maxColumn) { canonical = false; break; }
        for (let b = 0; b < a; ++b) if (previous[a] === previous[b] && !(pattern & bit(b))) { canonical = false; break; }
      }
      if (!canonical) continue;
      row[v] = pattern;
      for (let j = 0; j < 5; ++j) if (pattern & bit(j)) {
        column[j]++;
        previous[j] |= bit(v);
        graph[9 + j] |= bit(v);
      }
      graph[v] = (v < 7 ? 1 : 0) | (pattern << 9);
      choose(i + 1);
      for (let j = 0; j < 5; ++j) if (pattern & bit(j)) {
        column[j]--;
        previous[j] ^= bit(v);
        graph[9 + j] ^= bit(v);
      }
    }
  }
  choose(0);
}

function typeProfiles() {
  graph[0] = old;
  c[0] = 6;
  h[0] = 6;
  const opts = [{d:0,l:0}, {d:0,l:1}, {d:0,l:2}, {d:1,l:0}, {d:1,l:1}, {d:1,l:2}];
  function choose(v, delta, lambda) {
    if (v === 9) { chooseCut(delta, lambda); return; }
    for (let i = v === 1 || v === 7 ? 0 : types[v - 1]; i < opts.length; ++i) {
      const {d,l} = opts[i];
      if (delta + d > 1 || lambda + l > 1 + delta + d + (delta + d === 0 ? 1 : 0)) continue;
      const hs = 2 + 2*d - l;
      if (v < 7 && hs === 0) continue;
      types[v] = i;
      c[v] = 8 - d;
      h[v] = hs;
      if (v === 8 && lambda + l > 1 + delta + d) continue;
      choose(v + 1, delta + d, lambda + l);
    }
  }
  choose(1, 0, 0);
}

const rootSupport = pools.flat().reduce((mask, index) => mask | bit(index), 0);
const positive = (value) => Math.max(0, value);

function coverage({graph, c, h, delta}) {
  const grade = c.map((spokes, v) => spokes + h[v]);
  if (grade.some((b, v) => v !== 0 && b === 12)) throw new Error("Unexpected second grade-twelve high");
  const exclusive = grade.map((b) => b < 9 ? 0 : Infinity);
  exclusive[0] = 4 + delta;

  function evaluate(mask) {
    const selected = indices(mask);
    const omitted = indices(all ^ mask);
    const t = selected.length;
    const cross = graph.map((neighbors) => pop[neighbors & mask]);
    const shortfall = omitted.reduce((sum, v) => sum + positive(2 - cross[v]), 0);
    const highExcess = omitted.reduce((sum, v) => sum + positive(cross[v] - 2), 0);
    const deficit = selected.reduce((sum, v) => sum + 8 - c[v], 0);
    const bare = selected.reduce((sum, v) => sum + grade[v], 0);
    for (const v of omitted) {
      if (!exclusive[v] || v === 0 || grade[v] < 9) continue;
      const lost = h[v] - cross[v];
      const unmarkedShortage = shortfall - positive(2 - cross[v]);
      const unmarkedExcess = highExcess - positive(cross[v] - 2);
      const exactTwelve = (graph[0] & bit(v)) && (grade[v] === 10 && c[v] === 8 || grade[v] === 11 && c[v] === 7);
      for (let n = Math.max(grade[v] + lost, t); n <= 13; ++n) {
        const moves = n - grade[v];
        if (t > h[v] + 2 * moves - lost) continue;
        const r = positive(c[v] - moves + lost);
        if (r + t > n) continue;
        if (exactTwelve && (n !== 12 || t !== 6 || lost || r !== 6)) continue;
        const excess = unmarkedExcess + positive(cross[v] + r - 2);

        if (bare + 5 * (n - t) - excess < floor[n]) continue;
        const budget = 5 * n + 28 + t - deficit - r - floor[n];
        if (unmarkedShortage > budget) continue;
        exclusive[v] = Math.min(exclusive[v], positive(r - budget));
      }
    }
  }

  function subsets(remaining, chosen) {
    if (!remaining) {
      evaluate(chosen);
      return;
    }
    const next = remaining & -remaining;
    remaining ^= next;
    subsets(remaining, chosen);
    subsets(remaining & ~graph[31 - Math.clz32(next)], chosen | next);
  }

  subsets(all, 0);
  if (!exclusive.every(Number.isFinite)) throw new Error("Unexpected missing probe options");
  return exclusive.slice(1).reduce((sum, f, i) => sum + positive(f - ((rootSupport & bit(i + 1)) ? 1 : 0)), 0);
}

typeProfiles();
assert.deepEqual(stats, {
  typeProfiles: 24, cuts: 3028, completeGraphs: 227542,
  oldSpokeTests: 4224, typedGraphs: 56683, allProbes: 15091,
});
assert.deepEqual(Object.fromEntries(tally), {
  "0,0": 2070, "0,1": 1728, "1,0": 2429, "1,1": 3749, "1,2": 5115,
});
const distribution = {};
let minimum = Infinity;
let maximum = -Infinity;
for (const model of survivors) {
  const contacts = coverage(model);
  distribution[contacts] = (distribution[contacts] || 0) + 1;
  minimum = Math.min(minimum, contacts);
  maximum = Math.max(maximum, contacts);
  assert(contacts > 20, `Unexcluded low-contact requirement ${contacts}`);
}
assert.deepEqual([minimum, distribution[30], maximum], [30, 61, 60]);
console.log(JSON.stringify({stats, tally: Object.fromEntries(tally), distribution}, null, 2));
