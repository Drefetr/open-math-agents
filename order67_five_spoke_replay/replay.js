"use strict";

const assert = require("node:assert/strict");
const checks = new Map([
  ["old-y", require("./old_y").check],
  ["old-x", require("./old_x").check],
  ["old-c", require("./old_c").check],
]);

// Columns are profile, cuts, graph completions, optimistic graphs, exact labels and minimum incidence.
const expected = new Map([
  ["old-y", [["YXXXX", 64, 18146, 64, 64, 335]]],
  ["old-x", [
    ["XXXXX", 197, 59967, 364, 528, 267],
    ["XXXXV", 78, 31182, 167, 601, 284],
    ["YXXXX", 638, 69339, 33, 33, 318],
    ["YXXXV", 307, 46093, 0, 0, Infinity],
    ["YXXVV", 54, 14322, 0, 0, Infinity],
    ["AXXXX", 260, 49264, 319, 416, 287],
    ["AXXXV", 69, 19332, 215, 767, 294],
    ["RXXXX", 51, 15456, 65, 422, 299],
  ]],
  ["old-c", [
    ["CVVVVV", 7, 108, 0, 0, Infinity],
    ["AAVVVV", 16, 238, 0, 0, Infinity],
    ["CAVVVV", 27, 165, 0, 0, Infinity],
    ["AAAVVV", 67, 687, 0, 0, Infinity],
    ["PVVVVV", 3, 35, 0, 0, Infinity],
    ["DAVVVV", 11, 101, 0, 0, Infinity],
    ["CRVVVV", 11, 131, 0, 0, Infinity],
    ["CAJVVV", 5, 24, 0, 0, Infinity],
    ["AARVVV", 25, 326, 0, 0, Infinity],
    ["AAAJVV", 9, 88, 0, 0, Infinity],
  ]],
]);

const [phase = "all", ...extra] = process.argv.slice(2);
if (extra.length || (phase !== "all" && !checks.has(phase))) {
  console.error("Usage: node replay.js [all|old-y|old-x|old-c]");
  process.exit(2);
}

for (const scope of phase === "all" ? checks.keys() : [phase]) {
  const wanted = expected.get(scope);
  let i = 0;
  for (const [profile, totals] of checks.get(scope)()) {
    const [name, cuts, graphs, optimistic, labels, minIncidence] = wanted[i++];
    assert.equal(profile, name);
    assert.deepEqual(totals, {cuts, graphs, optimistic, labels, probes: labels, incidence: 0, cover: 0,
      minIncidence, minCover: Infinity}, `${scope} ${profile}`);
    console.log(scope, profile, JSON.stringify(totals));
  }
  assert.equal(i, wanted.length);
}
console.log("All requested finite replay assertions passed.");
