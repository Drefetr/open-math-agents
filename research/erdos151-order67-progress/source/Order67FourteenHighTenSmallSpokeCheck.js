// Small-low-spoke marked hub screen after the (9,7) and (9,5) exclusions.
function pop(mask) {
  let out = 0;
  while (mask) { out++; mask &= mask - 1; }
  return out;
}

function bits(mask) {
  const out = [];
  for (let i = 0; mask; i++, mask >>= 1) if (mask & 1) out.push(i);
  return out;
}

function perms(items) {
  if (!items.length) return [[]];
  return items.flatMap((item, i) => perms(items.filter((_, j) => i !== j)).map((tail) => [item, ...tail]));
}

function run(c, knownSeven, labeled) {
  const t = 10 - c;
  const w = 13 - t;
  const first = t + 1;
  const lowerOrdinary = 14 * t - 54;
  const counter = {profiles: 0, cuts: 0, completions: 0, passedProbes: 0, survivors: 0};
  const examples = [];
  const types = [];
  for (let low = 6; low >= 1; low--) for (let k = 0; k <= w; k++) {
    const b = low + 1 + k;
    if (b < 6 || b > 10 || b === 10 && low > 5) continue;
    let g = (b === 9 ? 10 : 12) - k;
    if (low === 6) g = [8, c === 1 || knownSeven >= 2 ? 6 : 8, 5][k];
    if (low === 5) g = [10, 10, 7, 5, 4][k];
    if (b === 10) g = low - 1;
    types.push({low, k, b, g});
  }
  const choices = Array.from({length: w + 1}, (_, k) => Array.from({length: 1 << w}, (_, mask) => mask).filter((mask) => pop(mask) === k));
  const labels = Array.from({length: w}, (_, i) => i);
  const relabelings = knownSeven === null ? perms(labels) : perms(labels.slice(0, knownSeven))
    .flatMap((seven) => perms(labels.slice(knownSeven)).map((other) => [...seven, ...other]));
  const remaps = (labeled ? [labels] : relabelings).map((p) => Array.from({length: 1 << w}, (_, mask) =>
    bits(mask).reduce((sum, i) => sum | (1 << p[i]), 0)));

  function testCut(profile, rows, eta, ordinary) {
    const adj = Array(14).fill(0);
    const columns = Array(w).fill(0);
    adj[0] = ((1 << t) - 1) << 1;
    for (let i = 0; i < rows.length; i++) {
      adj[i + 1] = 1 | (rows[i] << first);
      for (const j of bits(rows[i])) {
        adj[first + j] |= 1 << (i + 1);
        columns[j]++;
      }
    }
    if (columns.reduce((sum, n) => sum + Math.min(2, n), 0) < 21 - 2 * t + eta) return;
    if (knownSeven !== null && columns.slice(0, knownSeven).some((d) => d > 1)) return;
    counter.cuts++;
    const optional = [];
    for (let i = first; i < 14; i++) for (let j = i + 1; j < 14; j++) if (!(adj[i] & adj[j])) optional.push([i, j]);

    function finalized() {
      counter.completions++;
      const hh = adj.map(pop);
      const upper = [10, ...profile.map((kind) => kind.b)];
      for (let i = first; i < 14; i++) {
        const h = hh[i];
        const isSeven = knownSeven !== null && i < first + knownSeven;
        const cMax = knownSeven === null && h <= 1 ? 7 : 6;
        upper.push(isSeven ? 7 + h : h >= 5 ? 10 : Math.min(9, h + cMax));
      }
      const lowAt = (i) => upper[i] - hh[i];
      function fits(hub, support, order, retained, centered) {
        let raw = 5 * (order - pop(support));
        let delta = 0;
        for (const i of bits(support)) { raw += upper[i]; delta += 7 - lowAt(i); }
        const floor = order === 9 ? 52 : 63;
        if (raw - centered < floor) return false;
        let e = centered;
        for (let i = 0; i < 14; i++) {
          if (i === hub || support & (1 << i)) continue;
          const k = pop(adj[i] & support);
          delta += Math.max(0, 2 - k);
          e += Math.max(0, k - 2);
        }
        return raw - e >= floor && 5 * order + 28 - retained - delta >= floor;
      }

      function nineFits(hub, originalBare = 9) {
        const old = adj[hub];
        const low = lowAt(hub);
        if (fits(hub, old, 9, low, originalBare - 2)) return true;
        const test = (kept, r, excess, gain) => {
          if (fits(hub, kept, 10, r, excess)) return true;
          const prior = [];
          for (let i = 0; i < 14; i++) {
            if (i === hub || old & (1 << i) || adj[i] & kept) continue;
            const support = kept | (1 << i);
            if (fits(hub, support, 10, r, excess)) return true;
            if (gain === 2 && prior.some((j) => !(adj[j] & (1 << i)) && fits(hub, support | (1 << j), 10, r, excess))) return true;
            prior.push(i);
          }
          return false;
        };
        if (low > 0 && test(old, low - 1, originalBare - 3, 2)) return true;
        if (bits(old).some((i) => test(old ^ (1 << i), low, originalBare - 3, 2))) return true;
        return test(old, low, originalBare - 2, 1);
      }

      function strongest() {
        for (let i = 0; i <= t; i++) {
          if (upper[i] === 10 && !fits(i, adj[i], 10, lowAt(i), 8)) return false;
          if (upper[i] === 9 && !nineFits(i)) return false;
        }
        return true;
      }

      if (!strongest()) return;
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = first; i < 14; i++) {
          const old = upper[i];
          if (upper[i] === 10 && !fits(i, adj[i], 10, lowAt(i), 8)) upper[i]--;
          if (upper[i] === 9 && !nineFits(i)) upper[i]--;
          if (upper[i] < Math.max(6, hh[i])) return;
          changed ||= old !== upper[i];
        }
        if (changed && !strongest()) return;
      }
      counter.passedProbes++;

      // Ordinary extra-low link tests at selected spokes.
      let adjustedOrdinary = ordinary;
      for (let i = 1; i <= t; i++) {
        const {low, b, g} = profile[i - 1];
        let tighter = g;
        if (b === 6 && !nineFits(i, 6)) tighter = Math.min(tighter, low + 5);
        if (b === 7 && !fits(i, adj[i], 10, low, 5)) tighter = Math.min(tighter, low + 5);
        if (b === 7 && !nineFits(i, 7)) tighter = Math.min(tighter, low + 2);
        if (b === 8 && !fits(i, adj[i], 10, low, 6)) tighter = Math.min(tighter, low + 2);
        if (b === 8 && !nineFits(i, 8)) tighter = Math.min(tighter, low);
        if (knownSeven === 0) {
          if (b === 9 && !fits(i, adj[i], 10, low, 7)) tighter = Math.min(tighter, low);
          if (b === 8 && low === 6 && upper.filter((value) => value === 10).length === 1
            && upper.slice(first).every((value) => value <= 8)) tighter = Math.min(tighter, low - 1);
        }
        adjustedOrdinary += tighter - g;
      }
      if (adjustedOrdinary < lowerOrdinary) return;
      counter.survivors++;
      if (examples.length < 100) examples.push({profile: profile.map(({b, low}) => [b, low]), rows: [...rows], adj: [...adj], upper, ordinary: adjustedOrdinary});
    }

    function extend(index) {
      if (index === optional.length) return finalized();
      extend(index + 1);
      const [i, j] = optional[index];
      if (adj[i] & adj[j]) return;
      if (knownSeven !== null && (i < first + knownSeven && adj[i] || j < first + knownSeven && adj[j])) return;
      adj[i] |= 1 << j;
      adj[j] |= 1 << i;
      extend(index + 1);
      adj[i] ^= 1 << j;
      adj[j] ^= 1 << i;
    }
    extend(0);
  }

  const profile = [];
  function collectProfiles(start, eta, k, ordinary) {
    if (profile.length === t) {
      if (ordinary < lowerOrdinary || k < 21 - 2 * t + eta) return;
      counter.profiles++;
      const rows = [];
      function collectGroups(stabilizer) {
        const start = rows.length;
        if (start === t) return testCut(profile, rows, eta, ordinary);
        let end = start + 1;
        while (end < t && profile[end] === profile[start]) end++;
        const candidates = choices[profile[start].k];
        function collectRows(firstChoice) {
          if (rows.length === end) {
            const group = rows.slice(start);
            const fixesGroup = [];
            for (const remap of stabilizer) {
              const image = group.map((mask) => remap[mask]).sort((a, b) => a - b);
              let i = 0;
              while (i < group.length && image[i] === group[i]) i++;
              if (i === group.length) fixesGroup.push(remap);
              else if (image[i] < group[i]) return;
            }
            collectGroups(fixesGroup);
            return;
          }
          for (let i = firstChoice; i < candidates.length; i++) {
            rows.push(candidates[i]);
            collectRows(i);
            rows.pop();
          }
        }
        collectRows(0);
      }
      collectGroups(remaps);
      return;
    }
    for (let i = start; i < types.length; i++) {
      const kind = types[i];
      const cost = 6 - kind.low;
      if (eta + cost > 5 - (knownSeven ?? 0)) continue;
      profile.push(kind);
      collectProfiles(i, eta + cost, k + kind.k, ordinary + kind.g);
      profile.pop();
    }
  }
  collectProfiles(0, 0, 0, 0);
  console.log(c, knownSeven, JSON.stringify({counter, examples}));
  const expectedSurvivors = c === 1 || knownSeven === 2 ? 0 : 2;
  if (!labeled && counter.survivors !== expectedSurvivors) process.exitCode = 1;
}

const args = process.argv.slice(2);
const sevenArg = args.find((value) => value.startsWith('--seven='));
const knownSeven = sevenArg === undefined ? null : Number(sevenArg.slice(8));
const c = Number(args.find((value) => !value.startsWith('--')));
if (!(c === 1 && knownSeven === null || c === 2 && [0, 1, 2].includes(knownSeven))) {
  throw new Error('Use 1 or 2 --seven=0, 2 --seven=1, or 2 --seven=2.');
}
run(c, knownSeven, args.includes('--labeled'));
