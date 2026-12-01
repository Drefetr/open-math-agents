"use strict";

const fs = require("node:fs");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {projections} = require("./old_v_eleven_helper");

function profiles() {
  const types = [];
  for (let c = 8; c >= 3; c--) {
    for (let b = Math.min(11, 17 - c); b >= Math.max(c, 6); b--) {
      if (b === 11 && c < 5 || 17 - b - c > 3) continue;
      types.push({b, c});
    }
  }
  const result = [];
  const chosen = [];
  function combinations(first, deficit, grade) {
    if (deficit > 5) return;
    if (chosen.length === 4) {
      if (grade >= 38) result.push({
        high: chosen.map(({b, c}) => b - c),
        low: chosen.map(({c}) => c),
        deficit,
        excess: grade - 38,
      });
      return;
    }
    for (let i = first; i < types.length; i++) {
      const {b, c} = types[i];
      chosen.push(types[i]);
      combinations(i, deficit + 8 - c, grade + b);
      chosen.pop();
    }
  }
  combinations(0, 0, 0);
  return result;
}

function generate(first, last, output) {
  const all = profiles();
  assert.equal(all.length, 90);
  assert.ok(Number.isInteger(first) && Number.isInteger(last));
  assert.ok(0 <= first && first <= last && last < all.length);
  const counts = {profiles: last - first + 1, cuts: 0, graphs: 0};
  // Each record is fourteen u16 adjacency masks followed by four low labels.
  const buffer = Buffer.alloc(32 * 8192);
  const digest = createHash("sha256");
  let offset = 0;
  function flush() {
    let written = 0;
    while (written < offset) {
      const length = fs.writeSync(output, buffer, written, offset - written);
      assert.ok(length > 0, "Writing projections made no progress");
      written += length;
    }
    digest.update(buffer.subarray(0, offset));
    offset = 0;
  }
  for (const profile of all.slice(first, last + 1)) {
    for (const adj of projections(profile, counts)) {
      for (let v = 0; v < 14; v++) buffer.writeUInt16LE(adj[v], offset + 2 * v);
      for (let v = 0; v < 4; v++) buffer[offset + 28 + v] = profile.low[v];
      offset += 32;
      if (offset === buffer.length) flush();
      counts.graphs++;
    }
  }
  flush();
  return {...counts, sha256: digest.digest("hex")};
}

module.exports = {generate};
