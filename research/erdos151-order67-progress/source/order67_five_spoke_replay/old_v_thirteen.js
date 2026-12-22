"use strict";

const {bit, completions, edge, mark, old, p, screen, stats} = require("./checker");

const chosenW = [7, 8, 9, 10, 11, 12];
const omittedW = 13;
const [firstV, secondV, ...otherOld] = old;
const c = [7, 8, 8, 8, 8, 8];
const h = [3, 1, 1, 1, 1, 1];
const pairs = chosenW.flatMap((w, i) => chosenW.slice(i + 1).map(v => [w, v]));
const markSupport = [firstV, secondV, ...chosenW].reduce((mask, v) => mask | bit(v), 0);

function* skeletons(leaves, totals) {
  const graph = Array(14).fill(0);
  const need = h.slice();
  for (const v of [mark, ...old]) edge(graph, p, v);
  for (const v of leaves) {
    edge(graph, omittedW, v);
    need[v - chosenW[0]]--;
  }
  const extras = otherOld.map(v => [v, omittedW]);

  function* finish(index, firstPair) {
    if (index === otherOld.length) {
      if (need.some(Boolean)) return;
      totals.cuts++;
      yield* completions(graph, extras);
      return;
    }
    const row = otherOld[index];
    // These three old rows are interchangeable, including their optional edges.
    for (let i = firstPair; i < pairs.length; i++) {
      const [u, v] = pairs[i];
      const a = u - chosenW[0], b = v - chosenW[0];
      if (need[a] === 0 || need[b] === 0) continue;
      edge(graph, row, u);
      edge(graph, row, v);
      need[a]--;
      need[b]--;
      yield* finish(index + 1, i);
      need[a]++;
      need[b]++;
      graph[row] ^= bit(u) | bit(v);
      graph[u] ^= bit(row);
      graph[v] ^= bit(row);
    }
  }

  yield* finish(0, 0);
}

function* check() {
  // The omitted W center meets either A and V or two V's among the selected W.
  for (const [name, leaves] of [["A+V", [7, 8]], ["V+V", [8, 9]]]) {
    const totals = stats();
    const cfg = {chosenW, omitted: [omittedW], c, markC: 8, markF: 5, markR: 5,
      ambient: 17, forbidPY: false, extraFixed: [[firstV, 8], [secondV, 8]], noOldC: true, markSupport};
    for (const graph of skeletons(leaves, totals)) screen(graph, cfg, totals);
    yield [name, totals];
  }
}

module.exports = {check};
