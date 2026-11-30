"use strict";

const assert = require("node:assert/strict");

// The seven vertices in this check are the non-seven-spoke highs. Each
// weight is its number of seven-spoke bare leaves.
const order = 7;
const full = (1 << order) - 1;

function count(mask) {
  let result = 0;
  while (mask) {
    mask &= mask - 1;
    result++;
  }
  return result;
}

function vertices(mask) {
  const result = [];
  for (let v = 0; v < order; v++) {
    if (mask & (1 << v)) result.push(v);
  }
  return result;
}

function partitions(previous, remaining, prefix, result) {
  if (prefix.length === order) {
    if (remaining === 0) result.push(prefix);
    return;
  }
  const slotsAfterThis = order - prefix.length - 1;
  for (let a = Math.min(previous, remaining); a >= 0; a--) {
    if (remaining - a <= a * slotsAfterThis) {
      partitions(a, remaining - a, [...prefix, a], result);
    }
  }
}

function prospectiveSupports(weights, mark) {
  const options = [];
  for (let mask = 1; mask <= full; mask++) {
    if (mask & (1 << mark)) continue;
    const selected = vertices(mask);
    const total = selected.reduce((sum, v) => sum + weights[v], 0);
    const localTen = selected.length === 3 && total === 5;
    const maximumEleven = selected.length === 2 && total === 2;
    if (!localTen && !maximumEleven) continue;
    const omitted = vertices(full ^ mask);
    const crossings = omitted.map(v => 2 - weights[v] + Number(v === mark));
    if (crossings.every(c => 0 <= c && c <= selected.length)) {
      options.push({ mask, selected, omitted, crossings });
    }
  }
  return options;
}

function check(weights) {
  const adjacency = new Array(order).fill(0);
  const supports = weights.map((a, mark) => a ? prospectiveSupports(weights, mark) : null);
  let cuts = 0;
  let completions = 0;
  let survivors = 0;
  if (supports.some(options => options && options.length === 0)) {
    return { weights, cuts, completions, survivors };
  }

  function meetsSupport({ mask, selected, omitted, crossings }) {
    return selected.every(v => (adjacency[v] & mask) === 0 && count(adjacency[v]) + weights[v] === 4)
      && omitted.every((v, j) => count(adjacency[v] & mask) === crossings[j]);
  }

  function fillOmitted(edges, j) {
    if (j === edges.length) {
      completions++;
      if (supports.every(options => options === null || options.some(meetsSupport))) {
        survivors++;
      }
      return;
    }
    const [u, v] = edges[j];
    fillOmitted(edges, j + 1);
    if (adjacency[u] & adjacency[v]) return;
    adjacency[u] |= 1 << v;
    adjacency[v] |= 1 << u;
    fillOmitted(edges, j + 1);
    adjacency[u] ^= 1 << v;
    adjacency[v] ^= 1 << u;
  }

  // Vertex zero is active because the weights are sorted and sum to seven.
  // Enumerate at least one support for its own leaf terminal by fixing the
  // selected-vs-omitted cut before edges wholly in the omitted part.
  for (const { mask, selected, omitted, crossings } of supports[0]) {
    function fillCut(j) {
      if (j === omitted.length) {
        if (!selected.every(v => count(adjacency[v]) + weights[v] === 4)) return;
        cuts++;
        const edges = [];
        for (let i = 0; i < omitted.length; i++) {
          for (let k = i + 1; k < omitted.length; k++) {
            const u = omitted[i];
            const v = omitted[k];
            if ((adjacency[u] & adjacency[v]) === 0) edges.push([u, v]);
          }
        }
        fillOmitted(edges, 0);
        return;
      }
      const v = omitted[j];
      for (let neighbors = mask; ; neighbors = (neighbors - 1) & mask) {
        if (count(neighbors) === crossings[j]) {
          adjacency[v] = neighbors;
          for (const u of selected) {
            if (neighbors & (1 << u)) adjacency[u] |= 1 << v;
          }
          if (selected.every(u => count(adjacency[u]) + weights[u] <= 4)) {
            fillCut(j + 1);
          }
          for (const u of selected) adjacency[u] &= ~(1 << v);
          adjacency[v] = 0;
        }
        if (neighbors === 0) break;
      }
    }
    fillCut(0);
  }
  return { weights, cuts, completions, survivors };
}

const profiles = [];
partitions(3, 7, [], profiles);
const output = profiles.map(check);
assert.deepEqual(output.map(x => [x.cuts, x.completions, x.survivors]), [
  [0, 0, 0], [0, 0, 0], [4, 139, 0], [12, 336, 0],
  [18, 132, 0], [14, 232, 0], [60, 960, 0], [90, 1440, 0],
]);
console.log(JSON.stringify(output, null, 2));
