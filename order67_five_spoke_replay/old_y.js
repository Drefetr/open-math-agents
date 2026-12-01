"use strict";

const {bit, pop, vertices, edge, completions, p, mark, old, stats, screen} = require("./checker");

const chosenW = [7, 8, 9, 10, 11];
const omitted = [12, 13];

// The forced twelve at the old Y chooses p, another Y and four X.
function* skeletons(totals) {
  const pairs = Array.from({length: 32}, (_, mask) => mask).filter(mask => pop[mask] === 2);
  for (const markRow of [7, 14]) for (const u of pairs) for (const v of pairs) {
    if (u > v) continue;
    const need = [4, 2, 2, 2, 2].map((h, i) => h - Number(Boolean(markRow & bit(i)))
      - Number(Boolean(u & bit(i))) - Number(Boolean(v & bit(i))));
    if (need.some(n => n < 0) || need.reduce((sum, n) => sum + n, 0) !== 5) continue;
    const rows = need.flatMap((n, i) => Array(n).fill(chosenW[i]));
    const adj = Array(14).fill(0);
    for (const s of [mark, ...old]) edge(adj, p, s);
    for (const i of vertices(markRow)) edge(adj, mark, chosenW[i]);
    for (const [i, w] of rows.entries()) edge(adj, old[i], w);
    for (const i of vertices(u)) edge(adj, omitted[0], chosenW[i]);
    for (const i of vertices(v)) edge(adj, omitted[1], chosenW[i]);
    const extras = old.flatMap(s => omitted.map(w => [s, w]).filter(([a, b]) => !(adj[a] & adj[b])));
    extras.push(omitted);
    totals.cuts++;
    yield* completions(adj, extras);
  }
}

function check() {
  const totals = stats();
  const cfg = {chosenW, omitted, c: [7, 8, 8, 8, 8], markC: 7, markF: 6, markR: 6, ambient: 18, forbidPY: false};
  for (const graph of skeletons(totals)) screen(graph, cfg, totals);
  return [["YXXXX", totals]];
}

module.exports = {check};
