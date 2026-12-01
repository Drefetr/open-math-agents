// Marked ten containing a four-spoke degree-ten hub.
const D = [10, 4], X = [8, 6], V = [8, 7];
const p = 0, v = 1, firstS = 2, endS = 7, firstA = 7, firstQ = 10;

const maskBits = [[]];
const maskCounts = new Uint8Array(1 << 14);
for (let mask = 1; mask < maskCounts.length; mask++) {
  const bit = mask & -mask;
  maskBits.push([31 - Math.clz32(bit), ...maskBits[mask ^ bit]]);
  maskCounts[mask] = maskCounts[mask ^ bit] + 1;
}
const bits = (mask) => maskBits[mask];
const count = (mask) => maskCounts[mask];
const dump = process.argv.includes('--dump');

function solve(g, types, fellowLeaves, xMate = null, badOrdinaryLow = []) {
  const markX = xMate !== null;
  const mixed = badOrdinaryLow.length > 0;
  const omittedCount = g - types.filter(([, c]) => c === 7).length - Number(!markX) - fellowLeaves;
  if (omittedCount < 0 || omittedCount > 14 - firstQ) return;
  const isFellowLeaf = (i) => i >= firstS && i < firstS + fellowLeaves;
  const isOmittedSeven = (i) => i >= firstQ && i < firstQ + omittedCount;
  const deficit = 3 + types.reduce((sum, [, c]) => sum + 7 - c, 0);
  const raw = 40 + types.reduce((sum, [b]) => sum + b, 0);
  const boundLoss = (markX || mixed ? 10 : 9) - deficit, boundExtra = raw - (mixed ? 67 : 68);
  if (omittedCount + fellowLeaves > boundLoss || boundExtra < 0) return;
  const totals = {cuts: 0, completions: 0, passedBare: 0};
  const examples = [];
  const remaining = types.map(([b, c]) => b - c);
  if (markX) remaining[xMate]--;
  if (remaining.some((n) => n < 0)) return;
  const chosenColumns = [];

  function analyze() {
    totals.cuts++;
    const adj = Array(14).fill(0);
    const connect = (i, j) => { adj[i] |= 1 << j; adj[j] |= 1 << i; };
    for (let i = v; i < endS; i++) connect(p, i);
    if (markX) connect(v, firstA + xMate);
    for (const [i, mask] of chosenColumns) for (const j of bits(mask)) connect(i, firstA + j);
    const fixed = new Map([[p, D], [v, markX ? X : V], ...types.map((type, i) => [firstA + i, type])]);
    for (let i = firstS; i < firstS + fellowLeaves; i++) fixed.set(i, V);
    const optional = [];
    for (let i = firstQ; i < 14; i++) {
      if (isOmittedSeven(i) && adj[i]) continue;
      for (const j of [...Array.from({length: endS - firstS}, (_, k) => k + firstS), ...Array.from({length: 13 - i}, (_, k) => i + 1 + k)]) {
        if (!isFellowLeaf(j) && !(isOmittedSeven(j) && adj[j]) && !(adj[i] & adj[j])) optional.push([i, j]);
      }
    }

    function complete() {
      totals.completions++;
      const high = adj.map(count);
      const upper = high.map((h, i) => isOmittedSeven(i) ? 7 + h : fixed.has(i) ? fixed.get(i)[0] :
        h === 5 || h === 6 ? 10 : Math.min(9, 6 + h));
      const cAt = (i) => upper[i] - high[i];
      if (upper.some((b, i) => b < Math.max(6, high[i]))) return;

      function fits(mark, support, n, r, centered) {
        let B = 5 * (n - count(support)), deficiency = 0;
        for (const i of bits(support)) { B += upper[i]; deficiency += 7 - cAt(i); }
        const floor = n === 9 ? 52 : 63;
        if (B - centered < floor) return false;
        let E = centered;
        for (let i = 0; i < 14; i++) {
          if (i === mark || support & (1 << i)) continue;
          const d = count(adj[i] & support);
          E += Math.max(0, d - 2);
          deficiency += Math.max(0, 2 - d);
        }
        return B - E >= floor && 5 * n + 28 - r - deficiency >= floor;
      }

      function nineCanEnlarge(mark, bare, c) {
        const old = adj[mark];
        if (fits(mark, old, 9, c, bare - 2)) return true;
        function tryTen(kept, r, E, maxNew) {
          if (fits(mark, kept, 10, r, E)) return true;
          const added = [];
          for (let i = 0; i < 14; i++) {
            if (i === mark || old & (1 << i) || adj[i] & kept) continue;
            const support = kept | (1 << i);
            if (fits(mark, support, 10, r, E)) return true;
            if (maxNew === 2 && added.some((j) => !(adj[j] & (1 << i)) && fits(mark, support | (1 << j), 10, r, E))) return true;
            added.push(i);
          }
          return false;
        }
        if (c > 0 && tryTen(old, c - 1, bare - 3, 2)) return true;
        for (const i of bits(old)) if (tryTen(old ^ (1 << i), c, bare - 3, 2)) return true;
        return tryTen(old, c, bare - 2, 1);
      }

      function permits(i, b) {
        if (b === 10) return fits(i, adj[i], 10, b - high[i], 8);
        if (b === 9) return nineCanEnlarge(i, 9, b - high[i]);
        return true;
      }

      let changed = true;
      while (changed) {
        changed = false;
        for (let i = 0; i < 14; i++) {
          if (permits(i, upper[i])) continue;
          if (fixed.has(i)) return;
          upper[i]--;
          if (upper[i] < Math.max(6, high[i])) return;
          changed = true;
        }
      }
      for (const i of badOrdinaryLow) {
        const [b, c] = types[i];
        const mark = firstA + i;
        if (b === 9 ? !fits(mark, adj[mark], 10, c, 7) : !nineCanEnlarge(mark, 8, c)) return;
      }
      totals.passedBare++;
      if (dump || examples.length < 10) examples.push({adj: [...adj], upper: [...upper]});
    }

    function expand(index) {
      if (index === optional.length) return complete();
      expand(index + 1);
      const [i, j] = optional[index];
      if (adj[i] & adj[j]) return;
      if (isOmittedSeven(i) && adj[i] || isOmittedSeven(j) && adj[j]) return;
      connect(i, j);
      expand(index + 1);
      adj[i] ^= 1 << j;
      adj[j] ^= 1 << i;
    }
    expand(0);
  }

  function cuts(i, minMask, loss, extra) {
    if (i === 14) {
      if (remaining.every((n) => n === 0)) analyze();
      return;
    }
    const base = i < endS ? 1 : 2;
    for (let mask = minMask; mask < (isFellowLeaf(i) ? 1 : 8); mask++) {
      const d = count(mask);
      const newLoss = loss + Math.max(0, base - d), newExtra = extra + Math.max(0, d - base);
      if (newLoss > boundLoss || newExtra > boundExtra || isOmittedSeven(i) && d > 1) continue;
      const ids = bits(mask);
      if (ids.some((j) => remaining[j] === 0)) continue;
      for (const j of ids) remaining[j]--;
      chosenColumns.push([i, mask]);
      cuts(i < endS - 1 || i >= firstQ ? i + 1 : firstQ,
        i === endS - 1 || isOmittedSeven(i) && !isOmittedSeven(i + 1) ? 0 : mask, newLoss, newExtra);
      chosenColumns.pop();
      for (const j of ids) remaining[j]++;
    }
  }
  cuts(firstS, 0, 0, 0);
  console.log(g, xMate, fellowLeaves, JSON.stringify(types), JSON.stringify({totals, examples}));
  if (totals.passedBare && !dump) process.exitCode = 1;
}

const [mode, gArg, leavesArg = '*'] = process.argv.slice(2);
if (!['v', 'x', 'mixed'].includes(mode) || !/^[0-6]$/.test(gArg)) {
  throw Error('Expected v, x or mixed, g in 0..6, and an optional fellow leaf count.');
}
if (mode === 'mixed') {
  const g = Number(gArg);
  const P = [10, 5], E = [9, 4], E3 = [9, 3], T = [9, 6], U = [8, 5];
  if (g === 2) {
    solve(2, [P, E, X], 0, null, [1, 2]);
    solve(2, [P, E, X], 1, null, [1, 2]);
  } else if (g === 1) {
    solve(1, [E, E, T], 0, null, [0, 1]);
    for (const [gradeTen, gradeNine, gradeEight] of [[P, E, X], [P, E, U], [P, E3, X], [D, E, X]]) {
      solve(1, [gradeTen, gradeNine, gradeEight], 0, null, [1, 2]);
    }
  } else {
    throw Error('The exceptional mixed profiles apply at g=1 or g=2.');
  }
} else {
  const g = Number(gArg), markX = mode === 'x';
  const options = [];
  for (let b = 10; b >= 8; b--) {
    for (let c = (b === 10 ? 5 : b === 9 ? 6 : 7); c >= (b === 10 ? 4 : 0); c--) {
      options.push(b === 8 && c === 7 ? V : [b, c]);
    }
  }
  function collect(types, start, raw, delta) {
    if (types.length === 3) {
      if (raw < 28) return;
      for (let k = 0; k <= Math.min(5, g - Number(!markX)); k++) {
        if (leavesArg !== '*' && k !== Number(leavesArg)) continue;
        if (!markX) solve(g, types, k);
        else for (let i = 0; i < 3; i++) if (i === 0 || types[i] !== types[i - 1]) solve(g, types, k, i);
      }
      return;
    }
    for (let i = start; i < options.length; i++) {
      const type = options[i];
      const nextDelta = delta + 7 - type[1];
      if (nextDelta <= (markX ? 7 : 6)) collect([...types, type], i, raw + type[0], nextDelta);
    }
  }
  collect([], 0, 0, 0);
}
