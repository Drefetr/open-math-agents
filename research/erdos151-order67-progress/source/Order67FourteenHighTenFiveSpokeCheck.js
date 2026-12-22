// Screen the marked bare ten at a (9,5) high with an ordinary extra low.
const combinations = (xs, count, index = 0) => {
  if (count === 0) return [[]];
  const result = [];
  for (let i = index; i <= xs.length - count; i++) {
    for (const tail of combinations(xs, count - 1, i + 1)) result.push([xs[i], ...tail]);
  }
  return result;
};

function indices(mask) {
  const out = [];
  for (let i = 0; mask; i++, mask >>= 1) if (mask & 1) out.push(i);
  return out;
}

function size(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

const pairMasks = Array.from({length: 16}, (_, i) => i).filter((i) => size(i) === 2);
const singletonMasks = [1, 2, 4, 8];

function solve(c) {
  const targetDegrees = c.map((x) => 9 - x);
  const shortfall = 18 - targetDegrees.reduce((sum, x) => sum + x, 0);
  const counter = {cuts: 0, completions: 0, survivors: 0};
  const output = [];

  function completeCut(columns) {
    counter.cuts++;
    const adj = [16, 16, 16, 16, 15, ...columns];
    const columnsByHub = c.map((_, i) => columns.flatMap((mask, j) => mask & (1 << i) ? [j + 5] : []));
    for (let i = 0; i < 4; i++) for (const j of columnsByHub[i]) adj[i] |= 1 << j;
    const optional = combinations(Array.from({length: 9}, (_, i) => i + 5), 2)
      .filter(([i, j]) => !(adj[i] & adj[j]));
    const bareUpper = Array(14).fill(10);
    bareUpper[4] = 9;

    function degreeUppers() {
      for (let i = 5; i < 14; i++) {
        const d = size(adj[i]);
        bareUpper[i] = d >= 5 ? 10 : Math.min(9, 7 + d);
      }
    }

    function hubCanPass(i) {
      const support = adj[i];
      let raw = 5 * c[i] + 9;
      for (const j of columnsByHub[i]) raw += bareUpper[j];
      let excess = 8;
      for (let j = 0; j < 14; j++) {
        if (j === i || support & (1 << j)) continue;
        excess += Math.max(0, size(adj[j] & support) - 2);
      }
      return raw - excess >= 63;
    }

    function visit(index) {
      if (index === optional.length) {
        counter.completions++;
        degreeUppers();
        if (!c.every((_, i) => hubCanPass(i))) return;
        counter.survivors++;
        if (output.length < 3) output.push({adj: [...adj], upper: [...bareUpper]});
        return;
      }
      visit(index + 1);
      const [i, j] = optional[index];
      if (adj[i] & adj[j]) return;
      adj[i] ^= 1 << j;
      adj[j] ^= 1 << i;
      visit(index + 1);
      adj[i] ^= 1 << j;
      adj[j] ^= 1 << i;
    }
    visit(0);
  }

  function distributePairs(columns, counts, start) {
    if (columns.length === 9) {
      if (counts.every((x) => x === 0)) completeCut(columns);
      return;
    }
    for (let i = start; i < pairMasks.length; i++) {
      const mask = pairMasks[i];
      const positions = indices(mask);
      if (positions.some((j) => counts[j] === 0)) continue;
      columns.push(mask);
      for (const j of positions) counts[j]--;
      distributePairs(columns, counts, i);
      for (const j of positions) counts[j]++;
      columns.pop();
    }
  }

  function smallerColumns(columns, counts, deficit, start) {
    if (deficit === 0) {
      distributePairs(columns, counts, 0);
      return;
    }
    for (let i = start; i < 5; i++) {
      const mask = i === 0 ? 0 : singletonMasks[i - 1];
      const weight = i === 0 ? 2 : 1;
      if (deficit < weight || i > 0 && counts[i - 1] === 0) continue;
      columns.push(mask);
      if (i > 0) counts[i - 1]--;
      smallerColumns(columns, counts, deficit - weight, i);
      if (i > 0) counts[i - 1]++;
      columns.pop();
    }
  }
  smallerColumns([], [...targetDegrees], shortfall, 0);
  console.log(c, JSON.stringify({counter, output}));
  if (counter.survivors !== 0) process.exitCode = 1;
}

for (const c of [[5, 5, 5, 5], [4, 5, 5, 5], [3, 5, 5, 5], [4, 4, 5, 5]]) solve(c);
