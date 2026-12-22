// Relaxed support screen for seven degree-ten highs and six other highs.
'use strict';

const hubCount = 7;
const outsideCount = 13 - hubCount;
const hubMask = (1 << hubCount) - 1;
const outsideMask = (1 << outsideCount) - 1;
const masks = Array.from({ length: 1 << hubCount }, (_, mask) => mask);
const members = masks.map(mask =>
  Array.from({ length: hubCount }, (_, index) => index).filter(index => mask & (1 << index)));
const size = members.map(indices => indices.length);
const masksOfSize = Array.from({ length: outsideCount + 1 }, (_, count) =>
  masks.filter(mask => mask <= outsideMask && size[mask] === count));
const adjacency = new Int32Array(hubCount);
const degrees = new Int32Array(hubCount);
const edges = [];
for (let first = 0; first < hubCount; first++) {
  for (let second = first + 1; second < hubCount; second++) edges.push([first, second]);
}

const counts = { labelledGraphs: 0, graphClasses: 0, spokeAssignments: 0, survivors: 0 };
const graphBuckets = new Map();

function graphSeen() {
  // Graphs with distinct multisets of degree-and-neighbor-degree signatures
  // cannot be isomorphic. Within each bucket test every allowed bijection.
  const signatures = Array.from(adjacency, (mask, vertex) =>
    `${degrees[vertex]}:${members[mask].map(neighbor => degrees[neighbor]).sort().join('')}`);
  const key = signatures.slice().sort().join(',');
  let bucket = graphBuckets.get(key);
  if (!bucket) graphBuckets.set(key, bucket = []);
  if (bucket.length > 0) {
    const order = degrees.map((_, vertex) => vertex);
    order.sort((first, second) => degrees[second] - degrees[first]);
    for (const other of bucket) {
      const possibilities = signatures.map(signature =>
        other.signatures.flatMap((value, vertex) => value === signature ? [vertex] : []));
      const map = new Int32Array(hubCount);
      function canMap(index, remaining) {
        if (index === hubCount) return true;
        const vertex = order[index];
        for (const image of possibilities[vertex]) {
          if (!(remaining & (1 << image))) continue;
          let consistent = true;
          for (let previous = 0; previous < index; previous++) {
            const earlier = order[previous];
            if (Boolean(adjacency[vertex] & (1 << earlier)) !==
                Boolean(other.adjacency[image] & (1 << map[earlier]))) {
              consistent = false;
              break;
            }
          }
          if (!consistent) continue;
          map[vertex] = image;
          if (canMap(index + 1, remaining ^ (1 << image))) return true;
        }
        return false;
      }
      if (canMap(0, hubMask)) return true;
    }
  }
  bucket.push({ signatures, adjacency: Array.from(adjacency) });
  return false;
}

function evaluateGraph() {
  // A nonisolated degree-ten high has at least two degree-ten mates
  // at this order. An isolated one must use all six outside highs.
  if (degrees.includes(1)) return;
  counts.labelledGraphs++;
  if (graphSeen()) return;
  counts.graphClasses++;
  const lowSpokes = new Int32Array(hubCount);
  const supportSize = new Int32Array(hubCount);
  function chooseSpokeCounts(hub) {
    if (hub < hubCount) {
      for (const c of (degrees[hub] === 0 ? [4] : [4, 5])) {
        lowSpokes[hub] = c;
        supportSize[hub] = 10 - c - degrees[hub];
        chooseSpokeCounts(hub + 1);
      }
      return;
    }
    for (const [first, second] of edges) {
      if ((adjacency[first] & (1 << second)) && supportSize[first] + supportSize[second] > outsideCount) return;
    }
    counts.spokeAssignments++;
    const hubExcess = Array.from(adjacency, (mask, vertex) =>
      Array.from(adjacency, (other, target) =>
        target === vertex || (mask & (1 << target)) ? -1 : size[mask & other]));
    const allowances = Array.from(degrees, (degree, index) => 19 - 4 * lowSpokes[index] + degree);
    const supports = new Int32Array(hubCount);
    const usedExcess = new Int32Array(hubCount);
    const order = Array.from(degrees, (_, index) => index);
    order.sort((first, second) => supportSize[second] - supportSize[first]);
    function chooseSupports(index) {
      if (index === hubCount) {
        counts.survivors++;
        return;
      }
      const hub = order[index];
      for (const support of masksOfSize[supportSize[hub]]) {
        const increments = [];
        let ownExcess = 0;
        let feasible = true;
        for (let previous = 0; previous < index; previous++) {
          const other = order[previous];
          const overlap = size[support & supports[other]];
          if (adjacency[hub] & (1 << other)) {
            if (overlap !== 0) feasible = false;
          } else {
            const extra = Math.max(0, hubExcess[hub][other] + overlap - 2);
            increments.push([other, extra]);
            ownExcess += extra;
            if (usedExcess[other] + extra > allowances[other]) feasible = false;
          }
        }
        if (!feasible || ownExcess > allowances[hub]) continue;
        usedExcess[hub] = ownExcess;
        for (const [other, extra] of increments) usedExcess[other] += extra;
        supports[hub] = support;
        chooseSupports(index + 1);
        for (const [other, extra] of increments) usedExcess[other] -= extra;
      }
    }
    chooseSupports(0);
  }
  chooseSpokeCounts(0);
}

function chooseEdges(index) {
  if (index === edges.length) {
    evaluateGraph();
    return;
  }
  const [first, second] = edges[index];
  chooseEdges(index + 1);
  if (degrees[first] === 3 || degrees[second] === 3 || (adjacency[first] & adjacency[second])) return;
  adjacency[first] ^= 1 << second;
  adjacency[second] ^= 1 << first;
  degrees[first]++;
  degrees[second]++;
  chooseEdges(index + 1);
  degrees[first]--;
  degrees[second]--;
  adjacency[first] ^= 1 << second;
  adjacency[second] ^= 1 << first;
}

chooseEdges(0);
console.log(JSON.stringify(counts));
if (counts.survivors !== 0) throw new Error("A seven-hub support remains");
