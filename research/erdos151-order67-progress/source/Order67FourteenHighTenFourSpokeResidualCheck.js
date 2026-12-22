// Check the four optimistic completions remaining after the g=2 bare cut replay.
const assert = require('node:assert/strict');
const fs = require('node:fs');

const data = fs.readFileSync(process.argv[2]);
const result = JSON.parse(data.toString(data[0] === 255 ? 'utf16le' : 'utf8').trim().replace(/^4 2 /, ''));
assert.equal(result.counter.survivors, 4);
assert.equal(result.examples.length, 4);

const all = (1 << 14) - 1;
const bits = (mask) => Array.from({length: 14}, (_, i) => i).filter((i) => mask & (1 << i));

function choose(items, size) {
  if (size === 0) return [0];
  return items.flatMap((i, pos) => choose(items.slice(pos + 1), size - 1).map((mask) => mask | (1 << i)));
}

for (const {adj, upper, profile} of result.examples) {
  assert.deepEqual(profile, [[9, 6], [9, 6], [9, 6], [9, 6], [9, 6], [8, 5]]);
  assert.deepEqual(upper.flatMap((b, i) => b === 10 ? [i] : []), [0]);
  assert.deepEqual(upper.slice(7, 9), [8, 8]);

  const high = adj.map((mask) => bits(mask).length);
  assert.deepEqual(high.slice(7, 9), [1, 1]);
  const independent = (mask) => bits(mask).every((i) => !(adj[i] & mask));

  function fits(mark, support, order, retained, centered, grades = upper) {
    const selected = bits(support);
    const floor = order === 9 ? 52 : 63;
    const raw = 5 * (order - selected.length) + selected.reduce((sum, i) => sum + grades[i], 0);
    let excess = centered;
    let deficit = selected.reduce((sum, i) => sum + 7 + high[i] - grades[i], 0);
    for (const i of bits(all ^ (support | (1 << mark)))) {
      const crossing = bits(adj[i] & support).length;
      excess += Math.max(0, crossing - 2);
      deficit += Math.max(0, 2 - crossing);
    }
    return raw - excess >= floor && 5 * order + 28 - retained - deficit >= floor;
  }

  function bareEightCanGrow(mark, grades) {
    function visit(order, support, lows) {
      const centered = Math.max(0, lows + bits(support & adj[mark]).length - 2);
      if (order >= 9 && fits(mark, support, order, lows, centered, grades)) return true;
      if (order === 10) return false;
      const candidates = bits(all ^ (support | 1 << mark));
      const moves = [[support, lows, 1]];
      if (order > bits(support).length) moves.push([support, Math.max(0, lows - 1), 2]);
      for (const i of bits(support)) moves.push([support ^ (1 << i), lows, 2]);
      for (const [kept, keptLows, maxAdded] of moves) {
        for (let n = 0; n <= maxAdded; n++) {
          if (choose(candidates, n).some((added) =>
            independent(kept | added) && visit(order + 1, kept | added, keptLows))) return true;
        }
      }
      return false;
    }
    return visit(8, adj[mark], 7);
  }

  // Nonbare extras cannot be exact pure highs or have a common bare neighbor with the mark.
  function extraHighSupports(mate, n) {
    const candidates = bits(all ^ (adj[mate] | (1 << mate))).filter((i) =>
      (i > 5) && !(adj[i] & adj[mate]));
    const grades = [...upper];
    for (const mask of choose(candidates, n)) {
      if (!independent(mask)) continue;
      const actualUpper = [...grades];
      for (const i of bits(mask)) {
        if (actualUpper[i] === 9 && high[i] === 3) actualUpper[i] = 8;
      }
      if (fits(mate, adj[mate] | mask, 10, 7 - high[mate], 5, actualUpper)) return true;
    }
    return false;
  }

  function extraHighPairAtEight(mate) {
    const candidates = bits(all ^ (adj[mate] | (1 << mate))).filter((i) =>
      (i > 5) && !(adj[i] & adj[mate]));
    for (const mask of choose(candidates, 2)) {
      if (!independent(mask)) continue;
      const grades = [...upper];
      for (const i of bits(mask)) if (grades[i] === 9 && high[i] === 3) grades[i] = 8;
      if (fits(mate, adj[mate] | mask, 10, 8 - high[mate], 6, grades)) return true;
    }
    return false;
  }

  const witnessed = [7, 8].some((mark) => {
    const [mate] = bits(adj[mark]);
    if (mate < 9 || high[mate] !== 3 || upper[mate] !== 9) return false;
    const gradeSix = [...upper];
    gradeSix[mate] = 6;
    if (bareEightCanGrow(mark, gradeSix)) return false;
    if (extraHighPairAtEight(mate)) return false;
    for (let n = 0; n < 3; n++) if (extraHighSupports(mate, n)) return false;
    const mixed = choose(bits(all ^ (1 << mark)), 4).filter((mask) =>
      (mask & (1 << mate)) && independent(mask) && fits(mark, mask, 10, 5, 4));
    return mixed.length === 1 && bits(mixed[0]).every((i) =>
      i === 0 || (i >= 9 && upper[i] === 9 && high[i] === 3));
  });
  assert(witnessed, 'Expected a V with a mate satisfying every residual condition');
}
console.log('All four g=2 completions meet the residual private-count hypotheses.');
