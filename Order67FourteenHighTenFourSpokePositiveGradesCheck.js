// Exact bare grading of a sole-D high cut. Unspecified low contacts are relaxed.
const fs = require('node:fs');
const raw = fs.readFileSync(process.argv[2]);
const text = raw.toString(raw[0] === 255 ? 'utf16le' : 'utf8').trim();
const {examples, counter} = JSON.parse(text.slice(text.indexOf('{')));
if (examples.length !== counter.survivors) throw Error('Supply a complete --sole-ten --dump result.');
const all = (1 << 14) - 1;
const masks = [[]];
const count = new Uint8Array(1 << 14);
for (let mask = 1; mask <= all; mask++) {
  const bit = mask & -mask;
  masks.push([31 - Math.clz32(bit), ...masks[mask ^ bit]]);
  count[mask] = count[mask ^ bit] + 1;
}
const bits = mask => masks[mask];
const stats = {shapes: 0, exact: 0, bare: 0, ordinary: 0, survivingShapes: 0};
const retain = !process.argv.includes('--counts-only');
const remaining = [];
const only = process.argv.find(arg => arg.startsWith('--limit='));

for (const {adj, upper, profile} of (only ? examples.slice(0, Number(only.slice(8))) : examples)) {
  stats.shapes++;
  const before = stats.ordinary;
  const h = adj.map(mask => count[mask]);
  const b = [...upper];
  const c = i => b[i] - h[i];
  const strong = process.argv.includes('--also-small');
  const noObstruction = (i, j) => i !== j && !(adj[i] & 1 << j) && !(adj[i] & adj[j]);
  const star = adj[0];
  const isSelected = i => Boolean(star & 1 << i);
  const canShareOrdinary = (i, j) => noObstruction(i, j) && !(isSelected(i) && isSelected(j));
  if (b[0] !== 10 || h[0] !== 6 || b.slice(1).some(v => v > 9)) throw Error('Not a sole-D star.');
  const forced = bits(star).filter(i => b[i] === 9 && c(i) === 6);
  const wMasks = Array.from({length: 1 << 7}, (_, i) => i << 7).filter(mask => count[mask] === 4 &&
    bits(mask).every(i => !(adj[i] & mask)));
  const terminalOptions = forced.map(i => wMasks.filter(mask => ((mask | 1) & adj[i]) === adj[i]).map(mask => {
    let over = 0;
    let short = 0;
    for (const j of bits(all ^ (mask | 1 | 1 << i))) {
      const k = count[adj[j] & (mask | 1)];
      over += Math.max(0, k - 2);
      short += Math.max(0, 2 - k);
    }
    const hs = bits(mask);
    return {hs, needed: Math.max(34 + over, 21 + short + hs.reduce((sum, j) => sum + h[j], 0))};
  }));
  if (process.argv.includes('--fixed-mark-prune')) for (const mark of bits(star)) {
    if (b[mark] !== 9 || forced.includes(mark)) continue;
    const old = adj[mark];
    const avail = bits(all ^ (old | 1 << mark));
    const modes = [];
    function addMode(support, n, r, centered) {
      const hs = bits(support);
      const floor = n === 9 ? 52 : 63;
      let excess = centered;
      let shortfall = 0;
      for (const i of bits(all ^ (support | 1 << mark))) {
        const k = count[adj[i] & support];
        excess += Math.max(0, k - 2);
        shortfall += Math.max(0, 2 - k);
      }
      const needed = Math.max(floor + excess - 5 * (n - hs.length),
        floor - 5 * n - 28 + r + shortfall + hs.reduce((sum, i) => sum + 7 + h[i], 0));
      if (hs.reduce((sum, i) => sum + upper[i], 0) >= needed) modes.push({hs, needed});
    }
    function extend(kept, r, centered, maximum) {
      addMode(kept, 10, r, centered);
      const previous = [];
      for (const i of avail) {
        if (adj[i] & kept) continue;
        const next = kept | 1 << i;
        addMode(next, 10, r, centered);
        if (maximum === 2) for (const j of previous) if (!(adj[i] & 1 << j)) addMode(next | 1 << j, 10, r, centered);
        previous.push(i);
      }
    }
    addMode(old, 9, c(mark), 7);
    extend(old, c(mark), 7, 1);
    if (c(mark) > 0) extend(old, c(mark) - 1, 6, 2);
    for (const i of bits(old)) extend(old ^ 1 << i, c(mark), 6, 2);
    terminalOptions.push(modes);
  }

  function fits(mark, support, n, r, centered, ordinary, cap = null, pure = null) {
    const selected = bits(support);
    const floor = n === 9 ? 52 : 63;
    const bare = 5 * (n - selected.length) + selected.reduce((sum, i) => sum + b[i], 0);
    if (bare - centered < floor) return false;
    let excess = centered;
    let deficit = selected.reduce((sum, i) => sum + 7 - c(i), 0);
    if (cap) ordinary += selected.reduce((sum, i) => sum + 13 - cap[i] + Number(pure[i]), 0);
    for (const i of bits(all ^ (support | 1 << mark))) {
      const k = count[adj[i] & support];
      excess += Math.max(0, k - 2);
      ordinary += Math.max(0, k - 2);
      deficit += Math.max(0, 2 - k);
    }
    return bare - excess >= floor && 5 * n + 28 - r - deficit >= floor && ordinary <= (n === 9 ? 19 : 36);
  }

  function canGrow(mark, start, support0, r0, bareOldSize, ordinaryOldSize, cap = null, pure = null) {
    const original = adj[mark];
    const reached = new Set();
    function visit(n, support, r) {
      const key = (n * 8 + r) * (1 << 14) + support;
      if (reached.has(key)) return false;
      reached.add(key);
      const highOld = count[original & support];
      const E = Math.max(0, r + highOld - 2, bareOldSize - (n - start) - 2);
      const O = Math.max(E, ordinaryOldSize - (n - start) - 2);
      if (n === 8 && cap && O + bits(support).reduce((sum, i) => sum + 13 - cap[i] + Number(pure[i]), 0) <= 2) return true;
      if (n >= 9 && fits(mark, support, n, r, E, O, cap, pure)) return true;
      if (n === 10) return false;
      const available = bits(all ^ (support | 1 << mark));
      function extend(kept, lows, maxAdded) {
        if (visit(n + 1, kept, lows)) return true;
        const options = [];
        for (const i of available) {
          if (adj[i] & kept) continue;
          const next = kept | 1 << i;
          if (visit(n + 1, next, lows)) return true;
          if (maxAdded === 2 && options.some(j => !(adj[i] & 1 << j) && visit(n + 1, next | 1 << j, lows))) return true;
          options.push(i);
        }
        return false;
      }
      if (extend(support, r, 1)) return true;
      if (count[support] < n && extend(support, Math.max(0, r - 1), 2)) return true;
      return bits(support).some(i => extend(support ^ 1 << i, r, 2));
    }
    return visit(start, support0, r0);
  }

  const profileSum = bits(star).reduce((sum, i) => sum + b[i], 0);
  if (profileSum < 51 || !fits(0, star, 10, 4, 8, 8)) throw Error('Marked star failed its input bounds.');
  function check() {
    stats.exact++;
    const cap = b.map((v, i) => v === 10 || v === 9 && c(i) === 6 ? v : v === 9 ? 11 : v === 8 && h[i] <= 2 ? 10 : 13);
    const pure = b.map((v, i) => v === 10 || v === 9 && c(i) === 6);
    for (let i = 1; i < 14; i++) {
      if (b[i] < (strong ? 6 : 8)) continue;
      if (!canGrow(i, b[i], adj[i], c(i), b[i], b[i], cap, pure)) return;
    }
    stats.bare++;

    const ceil = b.map((_, i) => cap[i] - h[i]);
    const lowGood = b.map((v, i) => pure[i] || v === 9 && c(i) === 5 || v === 8 && c(i) === 6 && isSelected(i));
    for (let i = 1; i < 14; i++) {
      const grade = b[i], low = c(i);
      if (grade === 9 && !canGrow(i, 10, adj[i], low, 9, 10, cap, pure)) lowGood[i] = true;
      if (grade === 8 && !canGrow(i, 10, adj[i], low, 8, 10, cap, pure)) ceil[i] = Math.min(ceil[i], low + 2);
      if (grade === 8 && !canGrow(i, 9, adj[i], low, 8, 9, cap, pure)) lowGood[i] = true;
      if (grade === 7 && !canGrow(i, 10, adj[i], low, 7, 10, cap, pure)) ceil[i] = Math.min(ceil[i], low + 5);
      if (grade === 7 && !canGrow(i, 9, adj[i], low, 7, 9, cap, pure)) ceil[i] = Math.min(ceil[i], low + 2);
      if (grade === 6 && !canGrow(i, 9, adj[i], low, 6, 9, cap, pure)) ceil[i] = Math.min(ceil[i], low + 5);
      if (lowGood[i]) ceil[i] = low;
    }
    function optional(i, j) {
      return !pure[i] && !pure[j] && canShareOrdinary(i, j);
    }
    let changed = true;
    while (changed) {
      changed = false;
      for (let i = 1; i < 14; i++) {
        if (!lowGood[i] || pure[i]) continue;
        const extras = bits(all).filter(j => optional(i, j));
        if (extras.some((j, k) => extras.slice(k + 1).some(l => canShareOrdinary(j, l)))) continue;
        pure[i] = true;
        changed = true;
      }
    }
    for (let i = 0; i < 14; i++) {
      cap[i] = pure[i] ? b[i] : Math.min(cap[i], h[i] + ceil[i] + bits(all).filter(j => optional(i, j)).length);
      if (cap[i] < b[i]) throw Error('Invalid ordinary ceiling.');
    }

    const outside = bits(all ^ (star | 1));
    const zeros = outside.filter(i => !(adj[i] & star));
    const skippable = bits(star).filter(i => lowGood[i] && !pure[i]);
    const pairSlots = Math.min(Math.floor(zeros.length / 2), skippable.filter(i => zeros.some((j, k) => optional(i, j) &&
      zeros.slice(k + 1).some(l => optional(i, l) && canShareOrdinary(j, l)))).length);
    const fullCaps = outside.reduce((sum, j) => sum + Math.min(2, count[adj[j] & star] + bits(star).filter(i => optional(i, j)).length), 0);
    const cost = skippable.length - pairSlots;
    if (bits(star).reduce((sum, i) => sum + ceil[i] - Number(pure[i]), -cost) < 44 - fullCaps) return;
    if (outside.reduce((sum, i) => sum + Math.max(0, count[adj[i] & star] - 2), 8 + cost) +
      bits(star).reduce((sum, i) => sum + 13 - cap[i] + Number(pure[i]), 0) > 36) return;

    for (let i = 1; i < 14; i++) {
      if (b[i] < (strong ? 6 : 8)) continue;
      if (!canGrow(i, b[i], adj[i], c(i), b[i], b[i], cap, pure)) return;
    }
    stats.ordinary++;
    if (retain) remaining.push({adj, b: [...b], h, profile, ceil, cap, pure, lowGood});
  }

  function assign(i) {
    if (terminalOptions.some(options => !options.some(({hs, needed}) => hs.reduce((sum, j) => sum + b[j], 0) >= needed))) return;
    if (i === 14) return check();
    for (let v = upper[i]; v >= Math.max(6, h[i]); v--) {
      b[i] = v;
      assign(i + 1);
    }
    b[i] = upper[i];
  }
  assign(7);
  if (before < stats.ordinary) stats.survivingShapes++;
}

console.log(JSON.stringify({stats, remaining}));
