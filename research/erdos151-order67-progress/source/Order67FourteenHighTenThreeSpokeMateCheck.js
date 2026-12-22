// Marked ten from a failed domination probe at a seven-spoke leaf.
const P = [10, 5], D = [10, 4], T = [9, 6], R = [9, 5], X = [8, 6], V = [8, 7];
const ROWS = [[P,T,T], [P,T,R], [D,T,T], [P,P,T], [P,P,X], [P,P,V], [P,D,V]];
const p = 0, v = 1, firstS = 2, endS = 8, firstA = 8, endA = 11, firstQ = 11;

function bits(mask) {
  const out = [];
  for (let i = 0; mask; i++, mask >>= 1) if (mask & 1) out.push(i);
  return out;
}

function count(mask) {
  let n = 0;
  for (; mask; mask &= mask - 1) n++;
  return n;
}

function solve(g, types, xMate = null) {
  const markX = xMate !== null;
  const vSelected = types.includes(V);
  const omittedCount = g - Number(vSelected) - Number(!markX);
  if (omittedCount < 0) return;
  const isOmittedSeven = (i) => i >= firstQ && i < firstQ + omittedCount;
  const deficit = 4 + types.reduce((sum, [, c]) => sum + 7 - c, 0);
  const raw = 40 + types.reduce((sum, [b]) => sum + b, 0);
  const boundLoss = (markX ? 10 : 9) - deficit, boundExtra = raw - 68;
  if (omittedCount > boundLoss) return;
  const totals = {cuts: 0, completions: 0, passedBare: 0};
  const examples = [];
  const remaining = types.map(([b, c]) => b - c);
  if (markX) remaining[xMate]--;
  const chosenColumns = [];

  function analyze() {
    totals.cuts++;
    const adj = Array(14).fill(0);
    const connect = (i, j) => { adj[i] |= 1 << j; adj[j] |= 1 << i; };
    for (let i = v; i < endS; i++) connect(p, i);
    if (markX) connect(v, firstA + xMate);
    for (const [i, mask] of chosenColumns) for (const j of bits(mask)) connect(i, firstA + j);
    const fixed = new Map([[p, [10, 3]], [v, markX ? X : V], ...types.map((type, i) => [firstA + i, type])]);
    const optional = [];
    for (let i = firstQ; i < 14; i++) {
      if (isOmittedSeven(i) && adj[i]) continue;
      for (const j of [...Array.from({length: endS - firstS}, (_, k) => k + firstS), ...Array.from({length: 13 - i}, (_, k) => i + 1 + k)]) {
        if (!(isOmittedSeven(j) && adj[j]) && !(adj[i] & adj[j])) optional.push([i, j]);
      }
    }

    function complete() {
      totals.completions++;
      const high = adj.map(count);
      const upper = high.map((h, i) => isOmittedSeven(i) ? 7 + h : fixed.has(i) ? fixed.get(i)[0] :
        h >= 5 && h <= 7 ? 10 : Math.min(9, 6 + h));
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
      totals.passedBare++;
      if (examples.length < 10) examples.push({adj: [...adj], upper: [...upper]});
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
    for (let mask = minMask; mask < 8; mask++) {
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
  console.log(g, xMate, JSON.stringify(types), JSON.stringify({totals, examples}));
  if (totals.passedBare) process.exitCode = 1;
}

const args = process.argv.slice(2);
if (args.length === 0) {
  for (const g of [1, 2]) for (const types of ROWS) solve(g, types);
} else {
  const g = Number(args[0]);
  const options = [];
  for (let b = 10; b >= 8; b--) {
    for (let c = (b === 10 ? 5 : b === 9 ? 6 : 7); c >= 1; c--) {
      if (b === 10 && c < 3) continue;
      options.push(b === 8 && c === 7 ? V : [b, c]);
    }
  }
  function collect(types, start, raw, delta) {
    if (types.length === 3) {
      if (raw < 28) return;
      for (let i = 0; i < 3; i++) if (i === 0 || types[i] !== types[i - 1]) solve(g, types, i);
      return;
    }
    for (let i = start; i < options.length; i++) {
      const type = options[i];
      const nextDelta = delta + 7 - type[1];
      if (nextDelta <= 6) collect([...types, type], i, raw + type[0], nextDelta);
    }
  }
  collect([], 0, 0, 0);
}
