// Marked local-neighborhood screen for thirteen highs, unique (7,7), and no (10,5).
const pop = (mask) => {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
};

const bits = (mask) => {
  const positions = [];
  for (let position = 0; mask; position++, mask >>= 1) if (mask & 1) positions.push(position);
  return positions;
};

const stats = Object.fromEntries([6, 7].map((t) => [t, {cuts: 0, completions: 0, survivors: 0}]));

function spokeCanTerminate(adj, bareUpper, center) {
  const neighbors = adj[center];
  const v = 12;
  const mark = (size, highMask) => {
    const selected = bits(highMask);
    const raw = 5 * (size - selected.length) + selected.reduce((sum, i) => sum + bareUpper[i], 0);
    let excess = size === 9 ? 7 : 6;
    for (let o = 0; o < 13; o++) {
      if (o === center || highMask & (1 << o)) continue;
      const contacts = pop(adj[o] & highMask);
      excess += Math.max(0, contacts - 2);
    }
    return raw - excess >= (size === 9 ? 52 : 63);
  };
  if (mark(9, neighbors)) return true;

  // A T beside a degree-ten hub cannot use a four-high ten; a five-high
  // successor keeps every old high, adds v and another high and loses one low.
  for (let extra = 0; extra < 12; extra++) {
    const extraMask = 1 << extra;
    if (extra === center || neighbors & extraMask || adj[extra] & neighbors) continue;
    if (mark(10, neighbors | extraMask | (1 << v))) return true;
  }
  return false;
}

function checkCut(t, rows) {
  const c = 10 - t;
  const w = c + 1;
  const high = Array(13).fill(0);
  const bareUpper = Array(13);
  const columns = Array(w).fill(0);
  const selectedOrdinary = rows.reduce((sum, [mask, low]) => sum + (low === 6 ? [8, 6, 5] : [10, 10, 7, 7])[pop(mask)], 0);
  if (selectedOrdinary < 14 * t - 52) return;
  for (const [mask] of rows) for (const j of bits(mask)) columns[j]++;
  const delta = rows.some(([, c]) => c === 5) ? 1 : 0;
  if (columns.reduce((sum, degree) => sum + Math.min(2, degree), 0) < 2 * w - 1 + delta) return;
  // Use one representative under all W permutations.
  const canonicalKey = rows.map(([mask, low]) => mask + (low === 5 ? 1 << w : 0)).sort((a, b) => a - b);
  for (const permutation of permutations[w]) {
    const transformed = rows.map(([mask, low]) => bits(mask).reduce((next, j) => next | (1 << permutation[j]), low === 5 ? 1 << w : 0)).sort((a, b) => a - b);
    let i = 0;
    while (i < t && transformed[i] === canonicalKey[i]) i++;
    if (i < t && transformed[i] < canonicalKey[i]) return;
  }
  stats[t].cuts++;

  bareUpper[0] = 10;
  bareUpper[12] = 7;
  for (let i = 0; i < t; i++) {
    const [mask, low] = rows[i];
    const s = i + 1;
    bareUpper[s] = low + 1 + pop(mask);
    high[0] |= 1 << s;
    high[s] = 1 | (mask << (t + 1));
    for (const j of bits(mask)) high[t + 1 + j] |= 1 << s;
  }
  const optional = [];
  for (let i = 0; i < w; i++) for (let j = i + 1; j < w; j++) {
    if (!(high[t + 1 + i] & high[t + 1 + j])) optional.push([t + 1 + i, t + 1 + j]);
  }

  function complete(edgeIndex) {
    if (edgeIndex < optional.length) {
      complete(edgeIndex + 1);
      const [i, j] = optional[edgeIndex];
      if (!(high[i] & high[j])) {
        high[i] ^= 1 << j;
        high[j] ^= 1 << i;
        complete(edgeIndex + 1);
        high[i] ^= 1 << j;
        high[j] ^= 1 << i;
      }
      return;
    }
    stats[t].completions++;
    for (let i = t + 1; i < 12; i++) {
      const highDegree = pop(high[i]);
      bareUpper[i] = highDegree >= 6 ? 10 : Math.min(9, highDegree + 6);
    }
    for (let i = 1; i <= t; i++) {
      if (bareUpper[i] === 9 && rows[i - 1][1] === 6 && !spokeCanTerminate(high, bareUpper, i)) return;
    }
    stats[t].survivors++;
  }
  complete(0);
}

function permute(xs) {
  if (!xs.length) return [[]];
  return xs.flatMap((x, i) => permute(xs.filter((_, j) => j !== i)).map((suffix) => [x, ...suffix]));
}

const permutations = {4: permute([0, 1, 2, 3]), 5: permute([0, 1, 2, 3, 4])};

for (const t of [6, 7]) {
  const w = 11 - t;
  const masks = Array.from({length: 1 << w}, (_, i) => i);
  const ordinary = masks.filter((mask) => pop(mask) <= 2);
  const exceptional = masks.filter((mask) => pop(mask) <= 3);
  const rows = [];
  function collect(n, start, last) {
    if (n === 0) {
      if (last !== null) rows.push([last, 5]);
      checkCut(t, rows);
      if (last !== null) rows.pop();
      return;
    }
    for (let i = start; i < ordinary.length; i++) {
      rows.push([ordinary[i], 6]);
      collect(n - 1, i, last);
      rows.pop();
    }
  }
  collect(t, 0, null);
  for (const last of exceptional) collect(t - 1, 0, last);
}
console.log(JSON.stringify(stats, null, 2));
if (Object.values(stats).some(({survivors}) => survivors !== 0)) process.exitCode = 1;
