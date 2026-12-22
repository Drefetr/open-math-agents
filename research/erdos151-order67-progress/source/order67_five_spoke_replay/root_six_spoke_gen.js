"use strict";

const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const fs = require("node:fs");

const modes = new Map([
  ["twelve", {order: 12, highCount: 7, retained: 5, floor: 84}],
  ["thirteen", {order: 13, highCount: 9, retained: 4, floor: 95}],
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

function allowed(high, low) {
  const bare = high + low;
  return low >= 0 && low <= 8 && bare >= 6 && bare <= 11 &&
    bare + low <= 17 && (bare !== 11 || low === 6);
}

function edge(adj, a, b) {
  adj[a] ^= bit(b);
  adj[b] ^= bit(a);
}

function generate(mode, output) {
  assert.ok(modes.has(mode), `Unknown root scope ${mode}`);
  const {order, highCount: t, retained: r, floor} = modes.get(mode);
  const kept = 5;
  const outside = Array.from({length: 13 - t}, (_, i) => t + 1 + i);
  const selected = bit(t + 1) - 2;
  const cap = 5 * order + 28 + t - r - floor;
  const low = Array(14).fill(-1);
  const high = Array(14).fill(0);
  const adj = Array(14).fill(0);
  low[0] = 6;
  adj[0] = bit(kept + 1) - 2;
  const stats = {profiles: 0, cuts: 0, completions: 0};

  // Fourteen adjacency masks, fourteen pinned low labels plus one,
  // the selected high mask, the retained low count, and the order.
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

  const types = [];
  for (let cv = 0; cv <= 8; cv++) {
    for (let h = 0; h <= 7; h++) {
      if (allowed(h, cv)) types.push({low: cv, high: h});
    }
  }
  const possible = Array.from({length: 14}, (_, h) =>
    Array.from({length: 9}, (_, cv) => cv).some(cv => allowed(h, cv)));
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
    for (const v of outside) adj[v] = 0;

    function finish() {
      stats.cuts++;
      const optional = outside.flatMap(a =>
        outside.filter(b => a < b && !(adj[a] & adj[b])).map(b => [a, b]));
      function complete(position) {
        if (position === optional.length) {
          if (outside.some(v => !possible[pop[adj[v]]])) return;
          stats.completions++;
          write();
          return;
        }
        complete(position + 1);
        const [a, b] = optional[position];
        if (adj[a] & adj[b]) return;
        edge(adj, a, b);
        complete(position + 1);
        edge(adj, a, b);
      }
      complete(0);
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
        if (pop[mask] !== degrees[i]) continue;
        const hits = vertices(mask);
        // Prefer earlier equal-prefix columns, up to relabeling.
        if (hits.some(a => vertices((bit(a) - 1) & ~mask)
          .some(b => columns[a] === columns[b]))) continue;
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

  function assign(v, deficit, grade) {
    if (v > t) {
      cut(deficit, grade);
      return;
    }
    const atOld = v <= kept;
    const begin = v === 1 || v === kept + 1 ? 0 : profile[v - 2];
    for (let i = begin; i < types.length; i++) {
      const {low: cv, high: h} = types[i];
      const toOutside = h - Number(atOld);
      const nextDeficit = deficit + 8 - cv;
      if (toOutside < 0 || toOutside > outside.length || nextDeficit > cap) continue;
      profile[v - 1] = i;
      low[v] = cv;
      high[v] = h;
      assign(v + 1, nextDeficit, grade + h + cv);
    }
  }
  assign(1, 0, 0);
  flush();
  return {...stats, sha256: digest.digest("hex")};
}

module.exports = {generate};
