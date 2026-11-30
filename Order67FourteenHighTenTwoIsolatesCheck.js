'use strict';

const H = 14;
const CORE = 4;
const OUTSIDE = 8;
const MASKS = 1 << H;
const BITS = Uint8Array.from({length: MASKS}, (_, n) => {
  let k = 0;
  for (; n; n &= n - 1) k++;
  return k;
});
const ROWS = [
  [[9, 5], [9, 5], [9, 5], [9, 5]],
  [[9, 5], [9, 5], [9, 5], [9, 4]],
  [[9, 5], [9, 5], [9, 5], [8, 6]],
  [[9, 5], [9, 5], [9, 5], [8, 5]],
  [[9, 5], [9, 5], [9, 5], [8, 4]],
  [[9, 5], [9, 5], [9, 4], [8, 6]],
  [[9, 5], [9, 5], [9, 4], [8, 5]],
  [[9, 5], [9, 5], [9, 3], [8, 6]],
  [[9, 5], [9, 4], [9, 4], [8, 6]],
];

function indices(mask) {
  const out = [];
  for (let i = 0; mask; i++, mask >>= 1) if (mask & 1) out.push(i);
  return out;
}

function bitSum(values, mask) {
  let sum = 0;
  while (mask) {
    const bit = mask & -mask;
    sum += values[31 - Math.clz32(bit)];
    mask ^= bit;
  }
  return sum;
}

function canPassOrder(adj, mark, support, order, floor, retainedLow,
                      bare, deficit, highContacts) {
  const t = BITS[support];
  const crossAtMark = BITS[adj[mark] & support];
  const omitted = (MASKS - 1) ^ (support | (1 << mark));
  let raw = 5 * (order - t) + bitSum(bare, support);
  raw -= Math.max(0, retainedLow + crossAtMark - 2);
  let cap = 5 * order + 28 - retainedLow - bitSum(deficit, support);
  if (raw < floor || cap < floor) return false;
  let rest = omitted;
  while (rest) {
    const bit = rest & -rest;
    const vertex = 31 - Math.clz32(bit);
    const crossing = BITS[adj[vertex] & support];
    raw -= Math.max(0, crossing - 2);
    cap -= Math.max(0, 2 - crossing);
    if (raw < floor || cap < floor) return false;
    rest ^= bit;
  }
  return true;
}

function markedNeighborhood(adj, mark, b, c, bare, deficit) {
  const old = adj[mark];
  if (b === 9 &&
      canPassOrder(adj, mark, old, 9, 52, c, bare, deficit)) return true;
  for (const order of b === 9 ? [10] : [9, 10]) {
    const steps = order - b;
    const floor = order === 9 ? 52 : 63;
    const retainedMinimum = b - steps;
    const minOld = Math.max(0, retainedMinimum - c);
    const available = (MASKS - 1) ^ (old | (1 << mark));
    for (let kept = old; ; kept = (kept - 1) & old) {
      const nKept = BITS[kept];
      if (nKept >= minOld) {
        const retainedLow = Math.max(0, retainedMinimum - nKept);
        const maxAdditional = Math.min(2 * steps, order - retainedLow - nKept);
        let eligible = available;
        for (const i of indices(kept)) eligible &= ~adj[i];
        function choose(newMask, candidates, count) {
          if (canPassOrder(adj, mark, kept | newMask, order, floor, retainedLow,
                           bare, deficit)) return true;
          if (count === maxAdditional) return false;
          while (candidates) {
            const bit = candidates & -candidates;
            candidates ^= bit;
            const i = 31 - Math.clz32(bit);
            if (choose(newMask | bit, candidates & ~adj[i], count + 1)) return true;
          }
          return false;
        }
        if (maxAdditional >= 0 && choose(0, eligible, 0)) return true;
      }
      if (!kept) break;
    }
  }
  return false;
}

function typeAt(b, highDegree) {
  const c = b - highDegree;
  const pureR = b === 9 && c === 5;
  const typeD = b === 9 && c === 4;
  const typeQ = b === 8 && c === 6;
  const typeX = b === 8 && c === 5;
  return {
    b, c,
    deficit: 7 - c,
    ordinaryCost: pureR ? 5 : b === 9 ? 2 : typeQ || typeX ? 3 : 0,
    adjustedLow: pureR ? c - 1 : typeD || typeQ ? c :
      b === 9 || typeX ? c + 2 : 13 - highDegree,
  };
}

function requirements(adj, mark, type, order, support, retainedLow) {
  const t = BITS[support];
  const floor = order === 9 ? 52 : 63;
  const bareCenterExcess = Math.max(0, retainedLow + BITS[adj[mark] & support] - 2);
  let bareExtraExcess = 0;
  let shortage = 0;
  let omitted = (MASKS - 1) ^ (support | (1 << mark));
  while (omitted) {
    const bit = omitted & -omitted;
    const vertex = 31 - Math.clz32(bit);
    const crosses = BITS[adj[vertex] & support];
    bareExtraExcess += Math.max(0, crosses - 2);
    shortage += Math.max(0, 2 - crosses);
    omitted ^= bit;
  }
  return {
    vertices: indices(support),
    minBare: floor - 5 * (order - t) + bareCenterExcess + bareExtraExcess,
    maxDeficit: 5 * order + 28 - floor - retainedLow - shortage,
    maxOrdinaryCost: (order === 9 ? 19 : 36) - bareCenterExcess - bareExtraExcess,
    minAdjustedLow: 15 * t + retainedLow + 106 - 17 * order,
  };
}

function supportOptions(adj, mark, type, optimistic) {
  const {b, c} = type;
  const old = adj[mark];
  const result = [];
  function record(order, support, retainedLow) {
    const candidate = requirements(adj, mark, type, order, support, retainedLow);
    if (optionFits(candidate, optimistic)) result.push(candidate);
  }
  if (b === 9) record(9, old, c);
  for (let order = Math.max(9, b+1); order <= 10; order++) {
    const steps = order - b;
    const retainedMinimum = b - steps;
    const minOld = Math.max(0, retainedMinimum - c);
    const available = (MASKS - 1) ^ (old | (1 << mark));
    for (let kept = old; ; kept = (kept - 1) & old) {
      const nKept = BITS[kept];
      if (nKept >= minOld) {
        const retainedLow = Math.max(0, retainedMinimum - nKept);
        const maxAdditional = Math.min(2 * steps, order - retainedLow - nKept);
        let eligible = available;
        for (const i of indices(kept)) eligible &= ~adj[i];
        function choose(newMask, candidates, count) {
          record(order, kept | newMask, retainedLow);
          if (count === maxAdditional) return;
          while (candidates) {
            const bit = candidates & -candidates;
            candidates ^= bit;
            const i = 31 - Math.clz32(bit);
            choose(newMask | bit, candidates & ~adj[i], count + 1);
          }
        }
        if (maxAdditional >= 0) choose(0, eligible, 0);
      }
      if (!kept) break;
    }
  }
  return result;
}

function upperType(domain) {
  return {
    b: Math.max(...domain.map(type => type.b)),
    deficit: Math.min(...domain.map(type => type.deficit)),
    ordinaryCost: Math.min(...domain.map(type => type.ordinaryCost)),
    adjustedLow: Math.max(...domain.map(type => type.adjustedLow)),
  };
}

function optionFits(option, types) {
  let b = 0;
  let deficit = 0;
  let cost = 0;
  let adjustedLow = 0;
  for (const selected of option.vertices) {
    b += types[selected].b;
    deficit += types[selected].deficit;
    cost += types[selected].ordinaryCost;
    adjustedLow += types[selected].adjustedLow;
  }
  return b >= option.minBare && deficit <= option.maxDeficit &&
    cost <= option.maxOrdinaryCost && adjustedLow >= option.minAdjustedLow;
}

function typedCheck(adj, core, upperBare) {
  const domains = adj.map((row, i) => {
    const h = BITS[row];
    if (i < CORE || i >= CORE + OUTSIDE) return [typeAt(upperBare[i], h)];
    return [6, 7, 8, 9].filter(
      b => b <= upperBare[i] && b >= h,
    ).map(b => typeAt(b,h));
  });
  if (domains.some(domain => !domain.length)) return {survivors:0};
  const initial = domains.map(upperType);
  for (const [i, domain] of domains.entries()) {
    for (const type of domain) type.options = supportOptions(adj, i, type, initial);
  }
  const choices = [...domains];
  const relaxed = [...initial];
  function propagate() {
    let updated = true;
    while (updated) {
      updated = false;
      for (let i = 0; i < H; i++) {
        const remaining = choices[i].filter(
          type => type.options.some(option => optionFits(option, relaxed)),
        );
        if (!remaining.length) return false;
        if (remaining.length < choices[i].length) {
          choices[i] = remaining;
          relaxed[i] = upperType(remaining);
          updated = true;
        }
      }
    }
    return true;
  }
  if (!propagate()) return {survivors:0};
  const ordered = choices.map((_, i) => i).sort((i,j) => choices[i].length - choices[j].length);
  let survivors = 0;
  let example;
  function visit(index) {
    if (index === ordered.length) {
      survivors++;
      if (!example) example = relaxed.map(({b,c}) => [b,c]);
      return;
    }
    const i = ordered[index];
    const previous = relaxed[i];
    for (const type of choices[i]) {
      relaxed[i] = type;
      let possible = true;
      for (let j = 0; j < H; j++) {
        const fixed = relaxed[j].options;
        if (fixed ? !fixed.some(option => optionFits(option, relaxed)) :
          !choices[j].some(x => x.options.some(option => optionFits(option, relaxed)))) {
          possible = false;
          break;
        }
      }
      if (possible) visit(index + 1);
    }
    relaxed[i] = previous;
  }
  visit(0);
  return {survivors, example};
}
function solve(core) {
  const row = core.map(([b, c]) => b - c);
  const maxExcess = core.reduce((s, [b]) => s + b, 0) - 35;
  const totals = {cuts: 0, completions: 0, bareSurvivors: 0, typedShapes: 0, typedLabels: 0};
  const examples = [];
  const columns = [];
  function runCut() {
    totals.cuts++;
    const adj = Array(H).fill(0);
    for (let j = 0; j < OUTSIDE; j++) {
      adj[CORE+j] = columns[j];
      for (const i of indices(columns[j])) adj[i] |= 1 << (CORE+j);
    }
    const pending = [];
    for (let x = CORE; x < CORE+OUTSIDE; x++) {
      for (let y = x + 1; y < CORE+OUTSIDE; y++) {
        if ((adj[x] & adj[y]) === 0) pending.push([x,y]);
      }
    }
    function complete(k) {
      if (k === pending.length) {
        totals.completions++;
        const bare = adj.map((a, i) => {
          if (i < CORE) return core[i][0];
          if (i >= CORE + OUTSIDE) return 7;
          const h = BITS[a];
          return h >= 4 ? 9 : Math.min(8, 6 + h);
        });
        const deficit = adj.map((a, i) => 7 - bare[i] + BITS[a]);
        if (!core.every(([b,c], i) => markedNeighborhood(adj, i, b, c, bare, deficit))) return;
        totals.bareSurvivors++;
        const typed = typedCheck(adj, core, bare);
        if (!typed.survivors) return;
        totals.typedShapes++;
        totals.typedLabels += typed.survivors;
        if (examples.length < 2) examples.push({columns:[...columns], adj:[...adj], bare, typed:typed.example});
        return;
      }
      complete(k+1);
      const [x,y] = pending[k];
      if (adj[x] & adj[y]) return;
      adj[x] |= 1 << y;
      adj[y] |= 1 << x;
      complete(k+1);
      adj[x] ^= 1 << y;
      adj[y] ^= 1 << x;
    }
    complete(0);
  }
  function cut(start, slots, excess) {
    if (slots === 0) {
      if (row.every(x => x === 0)) runCut();
      return;
    }
    const sum = row.reduce((x,y) => x+y, 0);
    if (sum > 2*slots + maxExcess - excess || row.some(x => x > slots)) return;
    for (let mask = start; mask < 16; mask++) {
      const ownExcess = Math.max(0, BITS[mask]-2);
      if (excess + ownExcess > maxExcess) continue;
      const ids = indices(mask);
      if (ids.some(i => row[i] === 0)) continue;
      for (const i of ids) row[i]--;
      columns.push(mask);
      cut(mask, slots-1, excess+ownExcess);
      columns.pop();
      for (const i of ids) row[i]++;
    }
  }
  cut(0, OUTSIDE, 0);
  console.log(JSON.stringify({core, totals, examples}));
  if (totals.typedLabels !== 0) process.exitCode = 1;
}

const only = process.argv[2];
for (let i = 0; i < ROWS.length; i++) {
  if (only === undefined || Number(only) === i) solve(ROWS[i]);
}
