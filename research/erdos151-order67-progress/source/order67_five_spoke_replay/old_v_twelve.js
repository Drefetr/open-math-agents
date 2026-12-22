"use strict";

const assert = require("node:assert/strict");
const path = require("node:path");
const {spawnSync} = require("node:child_process");
const {bit, pop, vertices, edge, completions, p, mark, old, stats, screen,
  profileSkeletons} = require("./checker");

function checkEmpty(totals, cuts, graphs, name) {
  assert.deepEqual(totals, {...stats(), cuts, graphs}, name);
}

// Keeping p with six high anchors. Each omitted W has two incoming
// crossings and the other old spokes have one incoming crossing apiece.
function* keepSixSkeletons(degrees, totals) {
  const chosenW = [7, 8, 9, 10, 11];
  const omitted = [12, 13];
  const pairs = Array.from({length: bit(chosenW.length)}, (_, mask) => mask)
    .filter(mask => pop[mask] === 2);
  for (const u of pairs) for (const v of pairs) {
    if (u > v) continue;
    const need = degrees.map((h, i) => h - Number(Boolean(u & bit(i))) - Number(Boolean(v & bit(i))));
    if (need.some(n => n < 0) || need.reduce((a, b) => a + b, 0) !== 5) continue;
    const adj = Array(14).fill(0);
    for (const s of [mark, ...old]) edge(adj, p, s);
    const rows = need.flatMap((n, i) => Array(n).fill(chosenW[i]));
    for (const [i, w] of rows.entries()) edge(adj, old[i], w);
    for (const i of vertices(u)) edge(adj, omitted[0], chosenW[i]);
    for (const i of vertices(v)) edge(adj, omitted[1], chosenW[i]);
    const extras = old.flatMap(s => omitted.map(w => [s, w]));
    extras.push(omitted);
    totals.cuts++;
    yield* completions(adj, extras.filter(([a, b]) => !(adj[a] & adj[b])));
  }
}

function keepSix() {
  const profiles = [
    ["CVVVV", [5, 1, 1, 1, 1], [6, 8, 8, 8, 8], 21, 5241],
    ["AAVVV", [3, 3, 1, 1, 1], [7, 7, 8, 8, 8], 28, 5176],
  ];
  return profiles.map(([profile, degree, c, cuts, graphs]) => {
    const totals = stats();
    const cfg = {chosenW: [7, 8, 9, 10, 11], omitted: [12, 13], c,
      markC: 8, markF: 5, markR: 5, ambient: 17};
    for (const adj of keepSixSkeletons(degree, totals)) screen(adj, cfg, totals);
    checkEmpty(totals, cuts, graphs, profile);
    return {profile, totals};
  });
}

const selectedOld = [2, 3];
const omittedOld = [4, 5, 6];
const selectedW = [7, 8, 9, 10];
const omittedW = [11, 12, 13];

// Dropping p keeps two old A/V spokes. For the two old A case, their
// neighborhoods in the three omitted W either coincide or overlap once.
function* dropPSkeletons(aCount, degrees, totals) {
  const oldChoices = [[[0, 0]], [[3, 0]], [[3, 3], [3, 5]]][aCount];
  const rowVertices = [...omittedOld, ...omittedW];
  for (const oldRows of oldChoices) {
    const wants = [2, 2, 2, ...omittedW.map((_, i) =>
      2 - Number(Boolean(oldRows[0] & bit(i))) - Number(Boolean(oldRows[1] & bit(i))))];
    const rowMasks = [];
    const need = degrees.slice();
    const adj = Array(14).fill(0);
    for (const s of [mark, ...old]) edge(adj, p, s);
    for (const [i, row] of oldRows.entries()) {
      for (const j of vertices(row)) edge(adj, selectedOld[i], omittedW[j]);
    }

    function* rows(i) {
      if (i === wants.length) {
        if (need.some(Boolean)) return;
        const extras = omittedOld.flatMap(s => omittedW.map(w => [s, w]));
        for (const a of omittedW) for (const b of omittedW) if (a < b) extras.push([a, b]);
        totals.cuts++;
        yield* completions(adj, extras.filter(([a, b]) => !(adj[a] & adj[b])));
        return;
      }
      const owner = rowVertices[i];
      for (let mask = 0; mask < bit(selectedW.length); mask++) {
        if (pop[mask] !== wants[i] || (i > 0 && i < omittedOld.length && mask < rowMasks[i - 1])) continue;
        const members = vertices(mask);
        if (members.some(v => need[v] === 0)) continue;
        rowMasks[i] = mask;
        for (const v of members) {
          need[v]--;
          edge(adj, owner, selectedW[v]);
        }
        yield* rows(i + 1);
        for (const v of members) {
          need[v]++;
          adj[owner] ^= bit(selectedW[v]);
          adj[selectedW[v]] ^= bit(owner);
        }
      }
    }
    yield* rows(0);
  }
}

function dropP() {
  const profiles = [
    [0, "AAAA", [3, 3, 3, 3], [7, 7, 7, 7], 396, 10656],
    [0, "CAAV", [5, 3, 3, 1], [6, 7, 7, 8], 80, 322],
    [0, "CCVV", [5, 5, 1, 1], [6, 6, 8, 8], 30, 154],
    [1, "AAAV", [3, 3, 3, 1], [7, 7, 7, 8], 102, 6912],
    [1, "CAVV", [5, 3, 1, 1], [6, 7, 8, 8], 22, 232],
    [2, "AAVV", [3, 3, 1, 1], [7, 7, 8, 8], 26, 7453],
    [2, "CVVV", [5, 1, 1, 1], [6, 8, 8, 8], 1, 8],
  ];
  return profiles.map(([aCount, profile, degree, c, cuts, graphs]) => {
    const totals = stats();
    const cfg = {chosenW: selectedW, omitted: omittedW, c,
      markC: 8, markF: 6, markR: 6, ambient: 17, noOldC: true,
      extraFixed: selectedOld.map((v, i) => [v, i < aCount ? 7 : 8]),
      markSupport: [...selectedOld, ...selectedW].reduce((m, v) => m | bit(v), 0)};
    for (const adj of dropPSkeletons(aCount, degree, totals)) screen(adj, cfg, totals);
    checkEmpty(totals, cuts, graphs, `${aCount} ${profile}`);
    return {aCount, profile, totals};
  });
}

function* sevenProfiles() {
  const types = [];
  for (let deficit = 0; deficit <= 3; deficit++) {
    const c = 8 - deficit;
    for (let h = 0; h <= 1 + 2 * deficit; h++) {
      const b = h + c;
      if (b >= 6 && b <= 11) types.push({h, c, b, deficit});
    }
  }
  function* choose(assigned, first, deficit, grade) {
    if (assigned.length === 6) {
      if (grade >= 52) yield {h: assigned.map(x => x.h), c: assigned.map(x => x.c),
        ell: grade - 52, d: deficit};
      return;
    }
    for (let i = first; i < types.length; i++) {
      const type = types[i];
      if (deficit + type.deficit <= 3) {
        yield* choose([...assigned, type], i, deficit + type.deficit, grade + type.b);
      }
    }
  }
  yield* choose([], 0, 0, 0);
}

function keepSeven(python) {
  const projections = [];
  const positiveProfiles = [];
  const overall = stats();
  let profileCount = 0;
  for (const profile of sevenProfiles()) {
    profileCount++;
    const totals = stats();
    const cfg = {chosenW: [7, 8, 9, 10, 11, 12], omitted: [13], c: profile.c,
      markC: 8, markF: 2 + profile.d, markR: 5, ambient: 17, noOldC: true,
      onSurvivor: projection => projections.push(projection)};
    for (const adj of profileSkeletons(profile, 0, 3 - profile.d, totals)) screen(adj, cfg, totals);
    assert.ok(totals.graphs > 0, "Every seven-high profile has a bare completion.");
    for (const key of Object.keys(overall)) {
      overall[key] = key.startsWith("min") ? Math.min(overall[key], totals[key]) : overall[key] + totals[key];
    }
    if (totals.optimistic) positiveProfiles.push({profile, totals});
  }
  assert.equal(profileCount, 149);
  assert.deepEqual(overall, {cuts: 6942, graphs: 70689, optimistic: 17, labels: 27, probes: 27,
    incidence: 27, cover: 27, minIncidence: 120, minCover: 2});
  assert.equal(projections.length, 27);
  const verification = spawnSync(python, [path.join(__dirname, "old_v_twelve_verify.py")], {
    encoding: "utf8", input: JSON.stringify(projections),
  });
  if (verification.error) throw verification.error;
  assert.equal(verification.status, 0, verification.stderr);
  const certificate = JSON.parse(verification.stdout);
  assert.equal(certificate.verified, projections.length);
  return {profileCount, overall, positiveProfiles, certificate};
}

const modes = new Map([["keep-six", keepSix], ["drop-p", dropP], ["keep-seven", keepSeven]]);
const defaultPython = process.platform === "win32" ? "python" : "python3";

function run(mode = "all", {python = defaultPython} = {}) {
  assert.ok(mode === "all" || modes.has(mode), `Unknown order-twelve mode ${mode}`);
  const scopes = mode === "all" ? [...modes] : [[mode, modes.get(mode)]];
  return Object.fromEntries(scopes.map(([scope, check]) => [scope, check(python)]));
}

if (require.main === module) {
  const args = process.argv.slice(2);
  const mode = args[0] && args[0] !== "--python" ? args.shift() : "all";
  if ((mode !== "all" && !modes.has(mode)) ||
      (args.length && (args.length !== 2 || args[0] !== "--python" || !args[1]))) {
    console.error("Usage: node old_v_twelve.js [all|keep-six|drop-p|keep-seven] [--python EXECUTABLE]");
    process.exitCode = 2;
  } else {
    console.log(JSON.stringify(run(mode, {python: args[1]})));
  }
}

module.exports = {run};
