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
  const pureR = (b === 9 && c >= 5) || (b === 8 && c === 7);
  const typeQ = b === 8 && c === 6;
  return {
    b, c,
    deficit: 7 - c,
    ordinaryCost: pureR ? 14 - b : b === 9 ? 2 : typeQ ? 3 : 0,
    adjustedLow: pureR ? c - 1 : typeQ ? c :
      b === 9 ? c + 2 : 13 - highDegree,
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

function isKnownLowGood(type) {
  return (type.b===9 && type.c>=5) || (type.b===8 && type.c>=6);
}

function ordinaryDegreeUpper(type) {
  if ((type.b===9 && type.c>=5) || (type.b===8 && type.c===7)) return type.b;
  if (type.b===9) return 11;
  if (type.b===8 && type.c===6) return 10;
  return 13;
}

function canFitTPrivateGroups(adj, types, mark) {
  const old = adj[mark];
  const anchors = indices(old);
  let privateDeficit = 45 - 12;
  for (const i of anchors) {
    const upper = ordinaryDegreeUpper(types[i]);
    privateDeficit -= upper + (upper === types[i].b ? 1 : 2);
  }
  if (privateDeficit <= 0) return true;

  let held = ((MASKS-1) ^ (old | (1<<mark)));
  for (const i of anchors) held &= ~adj[i];
  const available = indices(held);
  const n = available.length;
  const full = (1<<n)-1;
  const lowBad = available.map(i => !isKnownLowGood(types[i]));
  if (Math.floor(3*lowBad.filter(Boolean).length/5) < privateDeficit) return false;
  const bareAdj = available.map(x => available.map(y => Boolean(adj[x] & (1<<y))));
  const pairLegal = available.map((x,i) => available.map((y,j) => {
    if (i===j || bareAdj[i][j]) return false;
    return optionFits(requirements(adj,mark,types[mark],10,old|(1<<x)|(1<<y),5),types);
  }));
  const gainMasks = [];
  for (let mask=1; mask<=full; mask++) {
    const count = BITS[mask];
    if (count < 2 || count > 5) continue;
    const group = indices(mask);
    if (count===2) {
      const [x,y]=group;
      if (lowBad[x] && lowBad[y] && pairLegal[x][y]) gainMasks.push([mask,1]);
      continue;
    }
    let bareConflict = false;
    const allowed = [];
    for (let i=0; i<count; i++) for (let j=i+1; j<count; j++) {
      const x=group[i], y=group[j];
      if (bareAdj[x][y]) bareConflict = true;
      allowed.push([i,j,pairLegal[x][y],lowBad[x] && lowBad[y]]);
    }
    if (bareConflict || allowed.some(([, , canMiss, canSee]) => !canMiss && !canSee)) continue;
    const graph = Array(count).fill(0);
    function visitPair(k) {
      if (k===allowed.length) {
        for (let a=0; a<count; a++) for (let b=a+1; b<count; b++) {
          for (let c=b+1; c<count; c++) {
            if (!(graph[a] & ((1<<b)|(1<<c))) && !(graph[b] & (1<<c))) return false;
          }
        }
        return true;
      }
      const [a,b,miss,see]=allowed[k];
      if (miss && visitPair(k+1)) return true;
      if (!see || (graph[a]&graph[b])) return false;
      // A grade-nine bad holder has at most two ordinary extras, one of which
      // is the low anchor. Thus it has at most one ordinary coholder.
      if ((types[available[group[a]]].b===9 && graph[a]) ||
          (types[available[group[b]]].b===9 && graph[b])) return false;
      graph[a]|=1<<b;
      graph[b]|=1<<a;
      const ok=visitPair(k+1);
      graph[a]^=1<<b;
      graph[b]^=1<<a;
      return ok;
    }
    if (visitPair(0)) gainMasks.push([mask,count-2]);
  }
  const dp = new Int8Array(1<<n);
  for (let mask=1; mask<=full; mask++) {
    for (const [subset,gain] of gainMasks) {
      if ((subset & mask) !== subset) continue;
      dp[mask] = Math.max(dp[mask], gain+dp[mask ^ subset]);
      if (dp[mask] >= privateDeficit) return true;
    }
  }
  return false;
}
function typedCheck(adj, known, legal, leaves) {
  const domains = adj.map((row, i) => {
    const h = BITS[row];
    if (known[i] !== null) return [typeAt(known[i], h)];
    return [6, 7, 8, 9].filter(
      b => legal(i, b, h),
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
  if (leaves && choices.filter(domain=>domain.every(isKnownLowGood)).length>=7) return {survivors:0};
  const ordered = choices.map((_, i) => i).sort((i,j) => choices[i].length - choices[j].length);
  let survivors = 0;
  let example;
  function visit(index) {
    if (index === ordered.length) {
      if (leaves && relaxed.filter(isKnownLowGood).length >= 7) return;
      for (let u=0; u<H; u++) if (relaxed[u].b===9 && relaxed[u].c===6 &&
          !canFitTPrivateGroups(adj,relaxed,u)) return;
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


function deficitLists(count, budget, low = 1) {
  if (!count) return [[]];
  const result = [];
  for (let d = low; d <= Math.min(7, budget); d++) {
    for (const tail of deficitLists(count - 1, budget - d, d)) result.push([d, ...tail]);
  }
  return result;
}

function rows(leaves) {
  const result = [];
  // Five grade-nine highs; by purity, any V already rules out the five pure types.
  for (const ds of deficitLists(5, 6)) {
    if (leaves > 0) continue; // All five are T/R, so they, the mark and a V give seven good.
    result.push({types: ds.map(d => [9, 7-d]), chosenLeaf: 0, directLeaves: 0});
  }
  // Four grade-nine highs plus a non-Z grade-eight high.
  for (let leafCross = 0; leafCross <= leaves; leafCross++) {
    for (let d8 = leafCross > 0 ? 2 : 1; d8 <= 2 + leafCross; d8++) {
      for (const ds of deficitLists(4, 6+leafCross-d8)) {
        result.push({types: [...ds.map(d => [9,7-d]),[8,7-d8]],
            chosenLeaf: 0, directLeaves: leafCross});
      }
    }
  }
  // The selected V gives no crossings to the other Z.
  if (leaves > 0) {
    for (const ds of deficitLists(4,8)) {
      result.push({types:[...ds.map(d => [9,7-d]),[8,7]],
          chosenLeaf:1,directLeaves:0});
    }
  }
  return result;
}

function solve(leaves, specification) {
  const {types, chosenLeaf, directLeaves} = specification;
  const degree = types.map(([b,c]) => b-c);
  const budget = types.reduce((s, [,c]) => s+7-c,0);
  const maxExcess = types.reduce((s, [b]) => s+b,0) - 44;
  const outsideCount = 6 + chosenLeaf;
  const startOutside = 6;
  const startZ = startOutside + outsideCount;
  const endZ = 14;
  const omittedLeafCount = leaves - chosenLeaf;
  const fixedLeafCrossings = directLeaves;
  const maxShort = 10-budget-2*(2-chosenLeaf)+fixedLeafCrossings;
  const total = {cuts:0, completions:0, optimistic:0, typedShapes:0, typedLabels:0};
  const examples = [];
  const markPatterns = new Set();
  for (let atMark = 0; atMark < 32; atMark++) {
    if (BITS[atMark] !== 3 || (chosenLeaf && (atMark & 16))) continue;
    const key = types.map(([b,c],i) => [b,c, (atMark>>i)&1]).sort().join('|');
    if (markPatterns.has(key)) continue;
    markPatterns.add(key);
    const needed = degree.map((d,i) => d - ((atMark>>i)&1) - (i===4 ? directLeaves : 0));
    if (needed.some(d => d < 0)) continue;
    const columns = [];

    function runCut() {
      total.cuts++;
      const adj = Array(H).fill(0);
      const known = [...types.map(([b]) => b),9,...Array(outsideCount).fill(null)];
      function join(x,y) {
        adj[x] |= 1<<y;
        adj[y] |= 1<<x;
      }
      for (let i=0; i<5; i++) if ((atMark>>i)&1) join(i,5);
      for (let j=0; j<outsideCount; j++) {
        for (const i of indices(columns[j])) join(i,startOutside+j);
      }
      for (let z=startZ; z<endZ; z++) {
        const leaf = z-startZ < omittedLeafCount;
        known.push(leaf ? 8 : 7);
        if (z-startZ < directLeaves) join(z,4);
      }
      const pending = [];
      for (let x=startOutside; x<startZ; x++) for (let y=x+1; y<startZ; y++) {
        if ((adj[x]&adj[y]) === 0) pending.push([x,y]);
      }
      function complete(i) {
        if (i === pending.length) {
          total.completions++;
          const legal = (v,b,h) => b >= h && b-h <= 6 &&
            (!(h >= 0 && ((chosenLeaf && (adj[v]&16)) ||
              (adj[v] & (((1<<omittedLeafCount)-1) << startZ)))) ||
              (b <=8 && !(b===8 && b-h===6)));
          const upper = adj.map((a,v) => {
            if (known[v] !== null) return known[v];
            for (let b=9; b>=6; b--) if (legal(v,b,BITS[a])) return b;
            return 0;
          });
          if (upper.includes(0)) return;
          const deficit = adj.map((a,v) => 7-upper[v]+BITS[a]);
          if (!types.every(([b,c],j) => markedNeighborhood(adj,j,b,c,upper,deficit))) return;
          total.optimistic++;
          const typed = typedCheck(adj, known, legal, leaves);
          if (!typed.survivors) return;
          total.typedShapes++;
          total.typedLabels+=typed.survivors;
          if (examples.length<2) examples.push({atMark,adj:[...adj],typed:typed.example});
          return;
        }
        complete(i+1);
        const [x,y] = pending[i];
        if (adj[x]&adj[y]) return;
        join(x,y);
        complete(i+1);
        adj[x]^=1<<y;
        adj[y]^=1<<x;
      }

      function assignRemainingLeafMates(z) {
        if (z === startZ + omittedLeafCount) {
          complete(0);
          return;
        }
        for (let x=startOutside; x<startZ; x++) {
          if (adj[x]&adj[z]) continue;
          join(x,z);
          assignRemainingLeafMates(z+1);
          adj[x]^=1<<z;
          adj[z]^=1<<x;
        }
      }
      assignRemainingLeafMates(startZ+directLeaves);
    }

    function distribute(start, remaining, excess, shortage) {
      if (!remaining) {
        if (needed.every(x => x===0)) runCut();
        return;
      }
      const crossings = needed.reduce((a,b) => a+b,0);
      if (needed.some(x => x>remaining) ||
        crossings>2*remaining+maxExcess-excess ||
        crossings<2*remaining-(maxShort-shortage)) return;
      for (let mask=start; mask<32; mask++) {
        const d = BITS[mask];
        const x = Math.max(0,d-2), s = Math.max(0,2-d);
        if (excess+x>maxExcess || shortage+s>maxShort) continue;
        const is = indices(mask);
        if (is.some(i => !needed[i])) continue;
        for (const i of is) needed[i]--;
        columns.push(mask);
        distribute(mask,remaining-1,excess+x,shortage+s);
        columns.pop();
        for (const i of is) needed[i]++;
      }
    }
    distribute(0, outsideCount, 0, 0);
  }
  console.log(JSON.stringify({leaves, ...specification, total, examples}));
  if (total.typedLabels !== 0 && leaves === 0) process.exitCode = 1;
}

const onlyLeaves = process.argv[2] ?? '0';
for (let m=0; m<=2; m++) {
  if (onlyLeaves !== undefined && Number(onlyLeaves)!==m) continue;
  for (const row of rows(m)) solve(m,row);
}
