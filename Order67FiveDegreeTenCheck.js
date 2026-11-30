// Support replay for exactly five degree-ten highs and eight other highs.
'use strict';

const hubCount = 5;
const outsideCount = 8;
const allOutside = (1 << outsideCount) - 1;
const bit = vertex => 1 << vertex;
const masks = Array.from({ length: allOutside + 1 }, (_, value) => value);
const members = masks.map(mask =>
  Array.from({ length: outsideCount }, (_, vertex) => vertex).filter(v => mask & bit(v))
);
const size = members.map(vertices => vertices.length);
const supportsOfSize = Array.from({ length: outsideCount + 1 }, (_, length) =>
  masks.filter(mask => size[mask] === length)
);

function triangleFreeHubGraphs() {
  const edges = [];
  const edgeBit = Array.from({ length: hubCount }, () => new Array(hubCount).fill(0));
  for (let p = 0; p < hubCount; p++) {
    for (let q = p + 1; q < hubCount; q++) {
      edgeBit[p][q] = edgeBit[q][p] = bit(edges.length);
      edges.push([p, q]);
    }
  }

  const triangles = [];
  for (let p = 0; p < hubCount; p++) {
    for (let q = p + 1; q < hubCount; q++) {
      for (let r = q + 1; r < hubCount; r++) {
        triangles.push(edgeBit[p][q] | edgeBit[p][r] | edgeBit[q][r]);
      }
    }
  }

  const permutations = [];
  function permute(order, used) {
    if (order.length === hubCount) {
      permutations.push(order.slice());
      return;
    }
    for (let p = 0; p < hubCount; p++) {
      if (used & bit(p)) continue;
      order.push(p);
      permute(order, used | bit(p));
      order.pop();
    }
  }
  permute([], 0);

  const seen = new Uint8Array(1 << edges.length);
  const representatives = [];
  for (let graph = 0; graph < seen.length; graph++) {
    if (seen[graph] || triangles.some(triangle => (graph & triangle) === triangle)) continue;
    const present = edges.filter((_, i) => graph & bit(i));
    const adjacency = new Array(hubCount).fill(0);
    for (const [p, q] of present) {
      adjacency[p] |= bit(q);
      adjacency[q] |= bit(p);
    }
    if (adjacency.some(neighbors => size[neighbors] > 3)) continue;
    representatives.push(adjacency);
    for (const permutation of permutations) {
      let image = 0;
      for (const [p, q] of present) image |= edgeBit[permutation[p]][permutation[q]];
      seen[image] = 1;
    }
  }
  return representatives;
}

function firstLabels(cell, count) {
  let prefix = 0;
  for (let i = 0; i < count; i++) prefix |= bit(members[cell][i]);
  return prefix;
}

const counts = {
  graphClasses: 0, spokeAssignments: 0, supports: 0,
  oneFourSpoke: 0, allFiveSpoke: 0
};

function checkCycleSupport(adjacency, lowSpokes, supports) {
  if (!adjacency.every(mask => size[mask] === 2)) {
    throw new Error('A support remains outside the five-cycle');
  }
  const columns = Array.from({ length: outsideCount }, (_, w) =>
    supports.reduce((result, support, hub) =>
      result | (support & bit(w) ? bit(hub) : 0), 0)
  );
  let a, expected;
  if (lowSpokes.filter(c => c === 4).length === 1 && lowSpokes.filter(c => c === 5).length === 4) {
    counts.oneFourSpoke++;
    a = lowSpokes.indexOf(4);
    expected = [5, 5, 9, 9, 10, 18, 18, 20];
  } else if (lowSpokes.every(c => c === 5)) {
    const singletons = columns.filter(mask => size[mask] === 1);
    if (singletons.length !== 1) throw new Error('Unexpected singleton pattern');
    counts.allFiveSpoke++;
    [a] = members[singletons[0]];
    expected = [1, 5, 9, 10, 10, 18, 20, 20];
  } else {
    throw new Error('Unexpected low-spoke counts');
  }

  // Relabel the cycle in order starting at the distinguished hub a.
  const order = [a, members[adjacency[a]][0]];
  while (order.length < hubCount) {
    const next = adjacency[order.at(-1)] & ~bit(order.at(-2));
    order.push(members[next][0]);
  }
  const relabelled = columns.map(mask =>
    order.reduce((result, hub, i) => result | (mask & bit(hub) ? bit(i) : 0), 0)
  ).sort((first, second) => first - second);
  if (relabelled.some((mask, i) => mask !== expected[i])) {
    throw new Error('Unexpected cycle support');
  }
}

for (const adjacency of triangleFreeHubGraphs()) {
  counts.graphClasses++;
  const degrees = adjacency.map(mask => size[mask]);
  const supportSizes = new Array(hubCount);
  const lowSpokes = new Array(hubCount);
  const allowances = new Array(hubCount);
  const supports = new Array(hubCount);
  const usedExcess = new Array(hubCount).fill(0);

  function chooseSpokes(p) {
    if (p < hubCount) {
      for (const c of [3, 4, 5]) {
        const width = 10 - c - degrees[p];
        const allowance = 19 - 4 * c + degrees[p];
        if (width > outsideCount || allowance < 0) continue;
        if (members[adjacency[p]].some(q => q < p && supportSizes[q] + width > outsideCount)) continue;
        supportSizes[p] = width;
        lowSpokes[p] = c;
        allowances[p] = allowance;
        chooseSpokes(p + 1);
      }
      return;
    }

    counts.spokeAssignments++;
    const order = Array.from({ length: hubCount }, (_, h) => h);
    order.sort((p, q) => supportSizes[q] - supportSizes[p] || degrees[q] - degrees[p] || p - q);

    function chooseSupports(index, cells) {
      if (index === hubCount) {
        counts.supports++;
        checkCycleSupport(adjacency, lowSpokes, supports);
        return;
      }
      const p = order[index];
      for (const support of supportsOfSize[supportSizes[p]]) {
        if (cells.some(cell => (support & cell) !== firstLabels(cell, size[support & cell]))) continue;
        const increments = [];
        let centerExcess = 0;
        let allowed = true;
        for (let previous = 0; previous < index; previous++) {
          const q = order[previous];
          const overlap = size[support & supports[q]];
          if (adjacency[p] & bit(q)) {
            if (overlap !== 0) {
              allowed = false;
              break;
            }
          } else {
            const sharedMates = size[adjacency[p] & adjacency[q]];
            const excess = Math.max(0, sharedMates + overlap - 2);
            centerExcess += excess;
            if (usedExcess[q] + excess > allowances[q]) {
              allowed = false;
              break;
            }
            increments.push([q, excess]);
          }
        }
        if (!allowed || centerExcess > allowances[p]) continue;
        supports[p] = support;
        usedExcess[p] = centerExcess;
        for (const [q, excess] of increments) usedExcess[q] += excess;
        const refined = [];
        for (const cell of cells) {
          if (cell & support) refined.push(cell & support);
          if (cell & ~support) refined.push(cell & ~support);
        }
        chooseSupports(index + 1, refined);
        for (const [q, excess] of increments) usedExcess[q] -= excess;
      }
    }
    chooseSupports(0, [allOutside]);
  }
  chooseSpokes(0);
}
console.log(JSON.stringify(counts));
if (counts.supports !== 10 || counts.oneFourSpoke !== 5 || counts.allFiveSpoke !== 5) {
  throw new Error('Unexpected support totals');
}
