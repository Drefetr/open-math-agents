// Optimistic marked-high cuts for the ten successor of a (9,7) hub.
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

const masks = Array.from({length: 16}, (_, i) => i);
const pairs = masks.filter((m) => count(m) === 2);
const triples = masks.filter((m) => count(m) === 3);
const alone = masks.filter((m) => count(m) <= 1);

function shapes(tenCount, base = [], limit = 5) {
  if (base.length === tenCount) {
    if (tenCount === 4) return [base];
    return Array.from({length: 8}, (_, c) => [...base, c]);
  }
  return Array.from({length: limit + 1}, (_, c) => c).flatMap((c) => shapes(tenCount, [...base, c], c));
}

function check(tenCount) {
  const totals = {marks: 0, cuts: 0, optimistic: 0, completionBound: 0, completions: 0, survivors: 0};
  const examples = [];
  for (const lows of shapes(tenCount)) {
    const sumDeficit = lows.reduce((sum, c) => sum + 7 - c, 0);
    if (sumDeficit > 9) continue;
    const degrees = lows.map((c, i) => (i < tenCount ? 10 : 9) - c);
    const maybeMarks = new Set();
    for (const mate of pairs) {
      const key = bits(mate).map((i) => `${i < tenCount ? 10 : 9}/${lows[i]}`).sort().join(',');
      if (maybeMarks.has(key)) continue;
      maybeMarks.add(key);
      totals.marks++;
      const required = degrees.map((d, i) => d - ((mate >> i) & 1));
      const cross = required.reduce((sum, n) => sum + n, 0);
      const columns = [];

      function withMask(mask, visit) {
        const selected = bits(mask);
        if (selected.some((s) => required[s] === 0)) return;
        for (const s of selected) required[s]--;
        columns.push(mask);
        visit();
        columns.pop();
        for (const s of selected) required[s]++;
      }

      function paintPairs(start) {
        if (columns.length === 9) {
          if (required.every((d) => d === 0)) examine(columns);
          return;
        }
        for (let i = start; i < pairs.length; i++) withMask(pairs[i], () => paintPairs(i));
      }

      function paintDeficient(deficit, start) {
        if (!deficit) return paintPairs(0);
        for (let i = start; i < alone.length; i++) {
          const weight = 2 - count(alone[i]);
          if (deficit >= weight) withMask(alone[i], () => paintDeficient(deficit - weight, i));
        }
      }

      function examine(cut) {
        totals.cuts++;
        const adj = Array(14).fill(0);
        adj[4] = mate;
        for (const i of bits(mate)) adj[i] |= 16;
        for (let j = 0; j < cut.length; j++) {
          adj[j + 5] = cut[j];
          for (const i of bits(cut[j])) adj[i] |= 1 << (j + 5);
        }
        const support = adj.slice(0, tenCount).map(bits);
        const optional = [];
        const potential = [...adj];
        for (let i = 5; i < 14; i++) for (let j = i + 1; j < 14; j++) {
          if (!(adj[i] & adj[j])) {
            optional.push([i, j]);
            potential[i] |= 1 << j;
            potential[j] |= 1 << i;
          }
        }

        function upper(i, possibleAdj) {
          if (i < tenCount) return 10;
          if (i <= 4) return 9;
          const d = count(possibleAdj[i]);
          return d >= 5 ? 10 : Math.min(9, 7 + d);
        }

        function passes(possibleAdj) {
          return support.every((highs, i) => {
            const raw = 5 * lows[i] + highs.reduce((sum, j) => sum + upper(j, possibleAdj), 0);
            if (raw < 71) return false;
            let excess = 8;
            const selected = adj[i];
            for (let j = 0; j < 14; j++) {
              if (j === i || selected & (1 << j)) continue;
              excess += Math.max(0, count(adj[j] & selected) - 2);
            }
            return raw - excess >= 63;
          });
        }

        function probeAll() {
          const upperBare = adj.map((_, i) => upper(i, adj));
          const highDegree = adj.map(count);
          const upperLow = upperBare.map((b, i) => b - highDegree[i]);

          function feasible(mark, support, order, retained, centerExcess) {
            let raw = 5 * (order - count(support));
            let deficit = 0;
            for (const i of bits(support)) {
              raw += upperBare[i];
              deficit += 7 - upperLow[i];
            }
            const floor = order === 9 ? 52 : 63;
            if (raw - centerExcess < floor) return false;
            let excess = centerExcess;
            for (let i = 0; i < 14; i++) {
              if (i === mark || support & (1 << i)) continue;
              const cross = count(adj[i] & support);
              excess += Math.max(0, cross - 2);
              deficit += Math.max(0, 2 - cross);
            }
            return raw - excess >= floor && 5 * order + 28 - retained - deficit >= floor;
          }

          function canBeNine(mark) {
            const old = adj[mark];
            const c = upperLow[mark];
            if (feasible(mark, old, 9, c, 7)) return true;
            const test = (retained, r, excess, maxNew) => {
              if (feasible(mark, retained, 10, r, excess)) return true;
              const hosts = [];
              for (let i = 0; i < 14; i++) {
                if (i === mark || old & (1 << i) || adj[i] & retained) continue;
                const extended = retained | (1 << i);
                if (feasible(mark, extended, 10, r, excess)) return true;
                if (maxNew === 2) for (const j of hosts) {
                  if (!(adj[j] & (1 << i)) && feasible(mark, extended | (1 << j), 10, r, excess)) return true;
                }
                hosts.push(i);
              }
              return false;
            };
            if (c > 0 && test(old, c - 1, 6, 2)) return true;
            for (const i of bits(old)) if (test(old ^ (1 << i), c, 6, 2)) return true;
            return test(old, c, 7, 1);
          }

          if (!lows.slice(0, tenCount).every((c, i) => feasible(i, adj[i], 10, c, 8))) return false;
          if (tenCount === 3 && !canBeNine(3)) return false;
          let changed = true;
          while (changed) {
            changed = false;
            for (let i = 5; i < 14; i++) {
              const oldBare = upperBare[i];
              if (upperBare[i] === 10 && !feasible(i, adj[i], 10, upperLow[i], 8)) {
                upperBare[i]--;
                upperLow[i]--;
              }
              if (upperBare[i] === 9 && !canBeNine(i)) {
                upperBare[i]--;
                upperLow[i]--;
              }
              if (upperBare[i] < Math.max(6, highDegree[i])) return false;
              changed ||= upperBare[i] !== oldBare;
            }
            if (changed) {
              if (!lows.slice(0, tenCount).every((c, i) => feasible(i, adj[i], 10, c, 8))) return false;
              if (tenCount === 3 && !canBeNine(3)) return false;
            }
          }
          return true;
        }

        if (!passes(potential)) return;
        totals.optimistic++;
        totals.completionBound += 2 ** optional.length;

        function complete(index) {
          if (index === optional.length) {
            totals.completions++;
            if (!passes(adj) || !probeAll()) return;
            totals.survivors++;
            if (examples.length < 3) examples.push({lows, cut: [...cut], adj: [...adj]});
            return;
          }
          complete(index + 1);
          const [i, j] = optional[index];
          if (adj[i] & adj[j]) return;
          adj[i] |= 1 << j;
          adj[j] |= 1 << i;
          complete(index + 1);
          adj[i] ^= 1 << j;
          adj[j] ^= 1 << i;
        }

        complete(0);
      }

      if (cross <= 18) paintDeficient(18 - cross, 0);
      if (tenCount === 4 && cross >= 18) {
        for (const triple of triples) withMask(triple, () => paintDeficient(19 - cross, 0));
      }
    }
  }
  console.log(tenCount, JSON.stringify({totals, examples}));
  if (totals.survivors !== 0) process.exitCode = 1;
}

check(3);
check(4);
