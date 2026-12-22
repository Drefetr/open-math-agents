"use strict";

const fs = require("node:fs");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");

const modes = new Map([
  ["eleven-no-a", {order: 11, lost: 0, entrants: 0}],
  ["eleven-with-a-forced", {order: 11, lost: 0, entrants: 0, forcedA: true}],
  ["eleven-four-eight-spoke", {order: 11, lost: 0, entrants: 0}],
  ["append", {order: 12, lost: 0, entrants: 1}],
  ["swap-high", {order: 12, lost: 1, entrants: 2}],
  ["swap-low-one", {order: 12, lost: 0, entrants: 1, lostLow: 1}],
  ["swap-low-two", {order: 12, lost: 0, entrants: 2, lostLow: 1}],
]);
const bit = vertex => 1 << vertex;
const positive = value => Math.max(0, value);
const pop = new Uint8Array(bit(14));
for (let mask = 1; mask < pop.length; mask++) pop[mask] = pop[mask >> 1] + (mask & 1);

function vertices(mask) {
  const result = [];
  while (mask) {
    const low = mask & -mask;
    result.push(31 - Math.clz32(low));
    mask ^= low;
  }
  return result;
}

function allowed(high, low, old) {
  const bare = high + low;
  return low >= 0 && low <= (old ? 7 : 8) && bare >= 6 && bare <= 11 &&
    bare + low <= 17 && (bare !== 11 || low >= 5 && (!old || low !== 6));
}

function pure(high, low) {
  const bare = high + low;
  return (bare === 9 && low === 8) || (bare === 10 && low === 7) ||
    (bare === 11 && (low === 5 || low === 6));
}

function edge(adj, a, b) {
  adj[a] ^= bit(b);
  adj[b] ^= bit(a);
}

function fourEightSpoke(adj, low, stats, write) {
  const old = [1, 2, 3, 4, 5, 6];
  const [x, y, z] = [11, 12, 13];
  low.fill(7, 1);
  low.fill(8, 7, 11);
  for (const v of old) adj[v] = 1;
  edge(adj, x, y);
  for (const v of [1, 2]) edge(adj, x, v);
  for (const v of [3, 4]) edge(adj, y, v);

  function addLeaves(index, first) {
    if (index === 4) {
      if (old.slice(0, 4).some(v => pop[adj[v]] !== 3) ||
          old.slice(4).some(v => pop[adj[v]] > 3)) return;
      // There are no remaining optional edges after fixing these columns.
      stats.cuts++;
      stats.completions++;
      write();
      return;
    }
    const leaf = 7 + index;
    for (let v = first; v <= 6; v++) {
      edge(adj, leaf, v);
      addLeaves(index + 1, v);
      edge(adj, leaf, v);
    }
  }

  for (let mask = 0; mask < bit(6); mask++) {
    if (pop[mask] !== 2 && pop[mask] !== 3) continue;
    stats.profiles++;
    const mates = vertices(mask).map(v => v + 1);
    for (const v of mates) edge(adj, z, v);
    // The V leaves have the same type, so sort their sole old mates.
    addLeaves(0, 1);
    for (const v of mates) edge(adj, z, v);
  }
}

function forcedOptions(adj, old, outside, low, high) {
  const wMask = outside.reduce((mask, v) => mask | bit(v), 0);
  const cases = [];
  for (const a of old.filter(v => low[v] === 7 && high[v] === 3)) {
    const supports = [];
    const mates = adj[a] & wMask;
    for (let mask = 0; mask < bit(outside.length); mask++) {
      if (pop[mask] !== 4) continue;
      const w = mask << outside[0];
      if (mates & ~w) continue;
      const chosen = vertices(w);
      const omitted = vertices(wMask ^ w);
      let excessS = 0;
      let shortageS = 0;
      for (const s of old) {
        if (s === a) continue;
        // Another old high already sees p, so needs one W contact.
        const contacts = pop[adj[s] & w];
        excessS += positive(contacts - 1);
        shortageS += positive(1 - contacts);
      }
      if (excessS + shortageS > 1) continue;
      let minShortage = shortageS;
      for (const v of omitted) {
        // A common old bare neighbor bars the potential W edge.
        const possible = chosen.filter(u => !(adj[u] & adj[v])).length;
        minShortage += positive(2 - possible);
      }
      if (excessS + minShortage <= 1) supports.push({w, chosen, omitted, excessS, shortageS});
    }
    if (!supports.length) return null;
    // The two old W mates of A are mandatory, leaving at most ten supports.
    assert.ok(supports.length <= 10);
    cases.push(supports);
  }
  assert.ok(cases.length, "Forced old-A scope requires an old A");
  return cases;
}

function forcedPass(adj, supports, tested, upperLow) {
  return supports.every((list, a) => list.some(({w, chosen, omitted, excessS, shortageS}, i) => {
    if (!(tested[a] & bit(i))) return false;
    let excess = excessS;
    let shortage = shortageS;
    for (const v of omitted) {
      const contacts = pop[adj[v] & w];
      excess += positive(contacts - 2);
      shortage += positive(2 - contacts);
    }
    if (excess + shortage > 1) return false;

    let deficit = 0;
    let grade = 0;
    let eight = 0;
    for (const v of chosen) {
      const high = pop[adj[v]];
      const low = upperLow[high];
      if (low < 0) return false;
      deficit += 8 - low;
      grade += high + low;
      eight += Number(low === 8);
    }
    // At most two W may have eight low spokes in this branch.
    const decrease = positive(eight - 2);
    return deficit + decrease + shortage <= 5 && grade - decrease >= 40 + excess;
  }));
}

function generate(mode, output) {
  assert.ok(modes.has(mode), `Unknown root scope ${mode}`);
  const {order, lost, entrants, forcedA = false, lostLow = 0} = modes.get(mode);
  const kept = 6 - lost;
  const t = kept + entrants;
  const r = 5 - lostLow;
  const old = Array.from({length: kept}, (_, i) => i + 1);
  const outside = Array.from({length: 13 - t}, (_, i) => t + 1 + i);
  const allOld = [...old, ...outside.slice(0, lost)];
  const oldMask = allOld.reduce((mask, v) => mask | bit(v), 0);
  const selected = bit(t + 1) - 2;
  const floor = order === 11 ? 74 : 84;
  const cap = 5 * order + 28 + t - r - floor;
  const low = Array(14).fill(-1);
  const high = Array(14).fill(0);
  const adj = Array(14).fill(0);
  low[0] = 5;
  adj[0] = oldMask;
  const stats = {profiles: 0, cuts: 0, ...(forcedA ? {allowedCuts: 0} : {}), completions: 0};

  // Adjacency masks, pinned low labels plus one, support mask, r, and order.
  const recordLength = 46;
  const buffer = Buffer.alloc(recordLength * 8192);
  const digest = createHash("sha256");
  let bytes = 0;
  function flush() {
    let written = 0;
    while (written < bytes) {
      const length = fs.writeSync(output, buffer, written, bytes - written);
      assert.ok(length > 0, "Writing projections made no progress");
      written += length;
    }
    digest.update(buffer.subarray(0, bytes));
    bytes = 0;
  }
  function write() {
    for (let v = 0; v < 14; v++) {
      buffer.writeUInt16LE(adj[v], bytes + 2 * v);
      buffer[bytes + 28 + v] = low[v] + 1;
    }
    buffer.writeUInt16LE(selected, bytes + 42);
    buffer[bytes + 44] = r;
    buffer[bytes + 45] = order;
    bytes += recordLength;
    if (bytes === buffer.length) flush();
  }

  if (mode === "eleven-four-eight-spoke") {
    fourEightSpoke(adj, low, stats, write);
    flush();
    return {...stats, sha256: digest.digest("hex")};
  }

  const types = [];
  for (let cv = 0; cv <= 8; cv++) {
    for (let h = 0; h <= 7; h++) {
      if (allowed(h, cv, false)) types.push({low: cv, high: h});
    }
  }
  const possible = [false, true].map(atOld => Array.from({length: 14}, (_, h) =>
    Array.from({length: 9}, (_, cv) => cv).some(cv => allowed(h, cv, atOld))));
  const upperLow = Array.from({length: 14}, (_, h) =>
    Array.from({length: 9}, (_, cv) => 8 - cv).find(cv => allowed(h, cv, false)) ?? -1);
  const profile = [];
  function cut(deficit, grade) {
    const excessCap = 5 * (order - t) + grade - floor - (kept + r - 2);
    if (excessCap < 0) return;
    const degrees = Array.from({length: t}, (_, i) => high[i + 1] - Number(i < kept));
    const suffix = Array(t + 1).fill(0);
    for (let i = t - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + degrees[i];
    const shortageCap = cap - deficit;
    if (2 * outside.length - suffix[0] > shortageCap) return;
    stats.profiles++;

    const counts = outside.map(() => 0);
    const columns = outside.map(() => 0);
    const prior = [];
    for (const v of outside) adj[v] = (oldMask & bit(v)) ? 1 : 0;

    function finish() {
      stats.cuts++;
      const supports = forcedA ? forcedOptions(adj, old, outside, low, high) : [];
      if (supports === null) return;
      if (forcedA) stats.allowedCuts++;
      const optional = outside.flatMap(a =>
        outside.filter(b => a < b && !(adj[a] & adj[b])).map(b => [a, b]));
      const initial = supports.map(list => bit(list.length) - 1);
      const masks = forcedA ? optional.map(([a, b]) => supports.map(list =>
        list.reduce((mask, {w}, i) => (w & bit(a)) && (w & bit(b)) ? mask : mask | bit(i), 0)
      )) : [];
      function complete(position, tested) {
        if (position === optional.length) {
          if (outside.some(v => !possible[Number(Boolean(oldMask & bit(v)))][pop[adj[v]]])) return;
          if (forcedA && !forcedPass(adj, supports, tested, upperLow)) return;
          stats.completions++;
          write();
          return;
        }
        complete(position + 1, tested);
        const [a, b] = optional[position];
        if (adj[a] & adj[b]) return;
        const next = forcedA ? tested.map((bits, i) => bits & masks[position][i]) : tested;
        if (forcedA && next.some(bits => bits === 0)) return;
        edge(adj, a, b);
        complete(position + 1, next);
        edge(adj, a, b);
      }
      complete(0, initial);
    }

    function place(i) {
      const shortage = counts.reduce((sum, h) => sum + positive(2 - h), 0);
      const excess = counts.reduce((sum, h) => sum + positive(h - 2), 0);
      if (shortage > shortageCap + suffix[i] || excess > excessCap) return;
      if (i === t) {
        finish();
        return;
      }
      const v = i + 1;
      const atOld = i < kept;
      const start = i > 0 && i !== kept && profile[i] === profile[i - 1] ? prior[i - 1] : 0;
      for (let mask = start; mask < bit(outside.length); mask++) {
        if (pop[mask] !== degrees[i] || atOld && lost && (mask & 1)) continue;
        // An entrant in a high swap sees the removed anchor ordinarily.
        if (lost && !atOld && pure(high[v], low[v]) && !(mask & 1)) continue;
        const hits = vertices(mask);
        // The lost old column stays fixed. Other equal-prefix columns
        // receive hits first in a lexicographically minimal row sequence.
        if (hits.some(a => vertices((bit(a) - 1) & ~mask)
          .some(b => b >= lost && columns[a] === columns[b]))) continue;
        prior[i] = mask;
        adj[v] = (atOld ? 1 : 0) | (mask << (t + 1));
        for (const a of hits) {
          counts[a]++;
          columns[a] |= bit(v);
          adj[outside[a]] |= bit(v);
        }
        place(i + 1);
        for (const a of hits) {
          counts[a]--;
          columns[a] ^= bit(v);
          adj[outside[a]] ^= bit(v);
        }
      }
    }
    place(0);
  }

  function assign(v, deficit, grade, hasOldA) {
    if (v > t) {
      if (!forcedA || hasOldA) cut(deficit, grade);
      return;
    }
    const atOld = v <= kept;
    const begin = v === 1 || v === kept + 1 ? 0 : profile[v - 2];
    for (let i = begin; i < types.length; i++) {
      const {low: cv, high: h} = types[i];
      const toOutside = h - Number(atOld);
      if (!allowed(h, cv, atOld) || toOutside < 0 ||
          toOutside > outside.length - (atOld ? lost : 0)) continue;
      if (mode === "append" && !atOld && (cv !== 8 || h !== 1)) continue;
      if (mode === "eleven-no-a" && atOld && cv === 7 && h === 3) continue;
      const nextDeficit = deficit + 8 - cv;
      if (nextDeficit + positive(kept - v) > cap) continue;
      profile[v - 1] = i;
      low[v] = cv;
      high[v] = h;
      assign(v + 1, nextDeficit, grade + h + cv, hasOldA || atOld && cv === 7 && h === 3);
    }
  }
  assign(1, 0, 0, false);
  flush();
  return {...stats, sha256: digest.digest("hex")};
}

module.exports = {generate};
