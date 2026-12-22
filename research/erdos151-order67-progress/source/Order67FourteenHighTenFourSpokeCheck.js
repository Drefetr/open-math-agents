// Four-spoke degree-ten hub without a seven-spoke mate.
const bitCounts = new Uint8Array(1 << 14);
const bitIndices = [[]];
for (let mask = 1; mask < bitCounts.length; mask++) {
  const bit = mask & -mask;
  bitCounts[mask] = bitCounts[mask ^ bit] + 1;
  bitIndices.push([31 - Math.clz32(bit), ...bitIndices[mask ^ bit]]);
}
const pop = (mask) => bitCounts[mask];
const bits = (mask) => bitIndices[mask];

function perms(items) {
  if (!items.length) return [[]];
  return items.flatMap((item, i) => perms(items.filter((_, j) => i !== j)).map((tail) => [item, ...tail]));
}

function run(c, knownSeven, labeled, capX, refine, mateType, etaMark, stronger, skipMates, early, allLeaves, shortBare, cutUpper, dump, sevenLowMark, privatePairs, tenMode, noAdjTen, strongX, pCount, requiredSpokeTerminals) {
  const t = 10 - c;
  const w = 13 - t;
  const first = t + 1;
  const second = tenMode === 'second-d' ? first : -1;
  if(pCount && (pCount<2 || pCount>7 || knownSeven!==0 || c!==4 || tenMode!=='any' || !skipMates)) {
    throw Error('An exact P count requires 2..7, no seven-spoke high, and --skip-mates.');
  }
  if (requiredSpokeTerminals && (c !== 4 || knownSeven !== 0 || ![2,3,4].includes(etaMark) || tenMode !== 'sole' || !capX)) {
    throw Error('The early spoke support test uses deficits 2 through 4, a sole-ten star, no seven-spoke high, and the exact X bound.');
  }
  const pMarks=Array.from({length:pCount},(_,j)=>first+j);
  const isExactP=i=>pMarks.includes(i);
  const fixedResidual=[...pMarks,...(second>=0?[second]:[])];
  const goal=i=>i===second?6:5;
  if ((second >= 0 || tenMode === 'sole') && (c !== 4 || knownSeven !== 0)) {
    throw Error('The exact degree-ten options use the zero-seven-spoke four-spoke branch.');
  }
  const lowerOrdinary = 14 * t - 54;
  const counter = {profiles: 0, cuts: 0, completions: 0, passedProbes: 0, ordinaryPass: 0, privatePass: 0, survivors: 0};
  if (cutUpper) counter.cutUpperRejects = 0;
  const examples = [];
  const types = [];
  for (let low = 6; low >= 1; low--) for (let k = 0; k <= w; k++) {
    const b = low + 1 + k;
    if (b < 6 || b > (skipMates || tenMode === 'sole' ? 9 : 10) || b === 10 && (low > 5 || second >= 0 && low === 4)) continue;
    let g = (b === 9 ? 10 : 12) - k;
    if (low === 6) g = [8, capX || knownSeven === 3 ? 6 : 8, 5][k];
    if (low === 5) g = [10, 10, 7, 5, 4][k];
    if (b === 10) g = low - 1;
    if (requiredSpokeTerminals && b === 8 && low >= 4) g = Math.min(g, low + 2);
    if (requiredSpokeTerminals && b === 7 && low >= 3) g = Math.min(g, low + 5);
    types.push({low, k, b, g});
  }
  const choices = Array.from({length: w + 1}, (_, k) => Array.from({length: 1 << w}, (_, mask) => mask).filter((mask) => pop(mask) === k));
  const labels = Array.from({length: w}, (_, i) => i);
  const relabelings = pCount ? perms(labels.slice(0,pCount)).flatMap((head)=>perms(labels.slice(pCount)).map(tail=>[...head,...tail])) :
    second >= 0 ? perms(labels.slice(1)).map((tail) => [0,...tail]) :
    knownSeven === null ? perms(labels) : perms(labels.slice(0, knownSeven))
      .flatMap((seven) => perms(labels.slice(knownSeven)).map((other) => [...seven, ...other]));
  const remaps = (labeled ? [labels] : relabelings).map((p) => Array.from({length: 1 << w}, (_, mask) =>
    bits(mask).reduce((sum, i) => sum | (1 << p[i]), 0)));
  const wFour = requiredSpokeTerminals ? choices[4] : [];
  const pack = (allowed) => {
    const packed = [0,0];
    for (let k = 0; k < wFour.length; k++) {
      if (allowed(wFour[k])) packed[k >> 5] |= 1 << (k & 31);
    }
    return packed;
  };
  const allowedFourPair = requiredSpokeTerminals ? Object.fromEntries(choices[2].map(ends => [ends, pack(mask => (mask & ends) !== ends)])) : {};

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
    const neededMates=Object.fromEntries(pMarks.map(i=>[i,1+Math.max(0,columns[i-first]-2) +
      rows.reduce((sum,mask,j)=>sum+((mask&1<<(i-first))?9-profile[j].b:0),0)]));
    if(pMarks.some(i=>columns[i-first]>3 || neededMates[i] > Math.min(pCount-1,5-columns[i-first])))return;
    if(pCount&&pMarks.reduce((sum,i)=>sum+neededMates[i],0)>2*Math.floor(pCount*pCount/4))return;
    if(pCount===2&&columns[0]+columns[1]<3)return;
    if(strongX&&pCount){
      const extraLowUpper=profile.reduce((sum,{g,low})=>sum+Math.max(0,g-low)+Number(g>low),0);
      const pShort=pMarks.reduce((sum,i)=>sum+Math.max(0,2-columns[i-first]),0);
      if(extraLowUpper<eta+pShort)return;
    }
    counter.cuts++;
    if(strongX) {
      const intrinsic = profile.reduce((sum,{b,low})=>sum+(b===10?4:b===9&&low===6?5:b===9?2:
        b===8&&low===6?3:0),0);
      if(8+intrinsic+columns.reduce((sum,n)=>sum+Math.max(0,n-2),0)>36) return;
    }
    if (privatePairs) {
      const lowGood = profile.filter(({b, low}) => b === 9 && low === 5 || b === 8 && low === 6 && capX).length;
      const zero = columns.filter((n) => n === 0).length;
      if (ordinary - Math.max(0, lowGood - Math.floor(zero / 2)) < lowerOrdinary) return;
    }
    if (early) {
      let ceiling = ordinary;
      for (let i = 1; i <= t; i++) {
        const {b, low, g} = profile[i - 1];
        if (!(b === 9 && low === 5 || b === 8 && low === 6 && capX)) continue;
        const candidates = Array.from({length: w}, (_, j) => first + j).filter((j) => !(adj[j] & (1 << i)));
        if (!candidates.some((j, index) => candidates.slice(index + 1).some((k) => !(adj[j] & adj[k])))) {
          ceiling -= g - (low - 1);
        }
      }
      if (ceiling < lowerOrdinary) return;
    }
    const optional = [];
    const seven = (i) => knownSeven !== null && i >= first && i < first + knownSeven;
    for (let i = first; i < 14; i++) for (let j = i + 1; j < 14; j++) {
      if(isExactP(i)&&isExactP(j)&&columns[i-first]+columns[j-first]<3)continue;
      if (!(adj[i] & adj[j]) && !(seven(i) && adj[i]) && !(seven(j) && adj[j])) optional.push([i, j]);
    }
    if(pCount) optional.sort((a,b)=>b.filter(isExactP).length-a.filter(isExactP).length);
    const spokeTerminalOptions = [];
    if (requiredSpokeTerminals) {
      const possible = [...adj];
      for (const [i,j] of optional) { possible[i] |= 1 << j; possible[j] |= 1 << i; }
      for (let s = 1; s <= t; s++) {
        if (profile[s-1].b !== 9 || profile[s-1].low !== 6) continue;
        const viable = pack(q => {
          if ((q & rows[s-1]) !== rows[s-1]) return false;
          const selected = (q << first) | 1;
          let bare = 35;
          let deficit = 3;
          for (const u of bits(q << first)) {
            const maxHigh = pop(possible[u]);
            const upper = Math.min(9, 6 + maxHigh);
            bare += upper;
            deficit += 7 - Math.min(6, upper - pop(adj[u]));
          }
          let excess = 6;
          for (let u = 1; u < 14; u++) {
            if (u === s || selected & 1 << u) continue;
            excess += Math.max(0, pop(adj[u] & selected) - 2);
            deficit += Math.max(0, 2 - pop(possible[u] & selected));
          }
          return bare - excess >= 63 && deficit <= 10;
        });
        if (!(viable[0] || viable[1])) return;
        spokeTerminalOptions.push(viable);
      }
    }
    const pairAllowance = requiredSpokeTerminals ? optional.map(([i,j]) => {
      const ends = (1 << (i-first)) | (1 << (j-first));
      return allowedFourPair[ends];
    }) : [];
    const potential = Object.fromEntries(fixedResidual.map(i=>[i,Array(optional.length+1).fill(0)]));
    const matePotential=Object.fromEntries(pMarks.map(i=>[i,Array(optional.length+1).fill(0)]));
    for(const i of fixedResidual)for(let j=optional.length-1;j>=0;j--)
      potential[i][j]=potential[i][j+1]+Number(optional[j].includes(i));
    for(const i of pMarks)for(let j=optional.length-1;j>=0;j--)
      matePotential[i][j]=matePotential[i][j+1]+Number(optional[j].includes(i)&&optional[j].every(isExactP));
    const pMask=pMarks.reduce((m,i)=>m|1<<i,0);
    function canCompleteMarks(index) {
      return fixedResidual.every(i=>pop(adj[i]) <= goal(i) && pop(adj[i])+potential[i][index]>=goal(i)) &&
        pMarks.every(i=>{
          if(pop(adj[i]&pMask)+matePotential[i][index]<neededMates[i])return false;
          if(pop(adj[i])!==5)return true;
          const support=adj[i];
          const B=25+bits(support).reduce((sum,j)=>sum+(j===0||isExactP(j)?10:j<=t?profile[j-1].b:9),0);
          let excess=8;
          for(let j=0;j<14;j++)if(j!==i&&!(support&1<<j))excess+=Math.max(0,pop(adj[j]&support)-2);
          return B-excess>=63;
        });
    }
    if(!canCompleteMarks(0))return;
    if (cutUpper) {
      const possible = [...adj];
      for (const [i, j] of optional) {
        possible[i] |= 1 << j;
        possible[j] |= 1 << i;
      }
      const maxGrade = [10, ...profile.map(({b}) => b)];
      const maxLow = [c, ...profile.map(({low}) => low)];
      for (let i = first; i < 14; i++) {
        const d = pop(adj[i]), upperH = pop(possible[i]);
        const cMax = seven(i) ? 7 : 6;
        if(isExactP(i)){maxGrade.push(10);maxLow.push(5);continue;}
        const degreeTen = !pCount && tenMode !== 'sole' && !seven(i) && d <= 6 && upperH >= 5;
        const b = degreeTen ? 10 : Math.min(9, cMax + (seven(i) ? Math.min(1, upperH) : upperH));
        maxGrade.push(b);
        maxLow.push(Math.min(cMax, b - d));
      }
      function optimistic(mark, support, n, r, centered) {
        const selected = bits(support);
        const floor = n === 9 ? 52 : 63;
        const B = 5 * (n - selected.length) + selected.reduce((sum, i) => sum + maxGrade[i], 0);
        let excess = centered;
        let deficit = selected.reduce((sum, i) => sum + 7 - maxLow[i], 0);
        if (B - excess < floor) return false;
        for (let i = 0; i < 14; i++) {
          if (i === mark || support & (1 << i)) continue;
          excess += Math.max(0, pop(adj[i] & support) - 2);
          deficit += Math.max(0, 2 - pop(possible[i] & support));
        }
        return B - excess >= floor && 5 * n + 28 - r - deficit >= floor;
      }
      function optimisticNine(mark) {
        const original = adj[mark], low = maxLow[mark];
        if (optimistic(mark, original, 9, low, 7)) return true;
        function enlarged(kept, r, excess, maxAdded) {
          if (optimistic(mark, kept, 10, r, excess)) return true;
          const previous = [];
          for (let i = 0; i < 14; i++) {
            if (i === mark || original & (1 << i) || adj[i] & kept) continue;
            const next = kept | 1 << i;
            if (optimistic(mark, next, 10, r, excess)) return true;
            if (maxAdded === 2 && previous.some((j) => !(adj[i] & 1 << j) &&
              optimistic(mark, next | 1 << j, 10, r, excess))) return true;
            previous.push(i);
          }
          return false;
        }
        if (low > 0 && enlarged(original, low - 1, 6, 2)) return true;
        if (bits(original).some((i) => enlarged(original ^ 1 << i, low, 6, 2))) return true;
        return enlarged(original, low, 7, 1);
      }
      for (let i = 0; i <= t; i++) {
        if (maxGrade[i] === 10 && !optimistic(i, adj[i], 10, maxLow[i], 8) ||
          maxGrade[i] === 9 && !optimisticNine(i)) {
          counter.cutUpperRejects++;
          return;
        }
      }
    }

    function finalized() {
      counter.completions++;
      const hh = adj.map(pop);
      if (fixedResidual.some(i=>hh[i]!==goal(i))) return;
      const upper = [10, ...profile.map((kind) => kind.b)];
      for (let i = first; i < 14; i++) {
        if(isExactP(i)){upper.push(10);continue;}
        const h = hh[i];
        const isSeven = knownSeven !== null && i < first + knownSeven;
        const cMax = knownSeven === null && h <= 1 ? 7 : 6;
        const forbiddenDLeaf = allLeaves && h === 6 && i >= first + knownSeven &&
          bits(adj[i]).some((z) => z >= first && z < first + knownSeven);
        const atD = second >= 0 && (adj[i] & 1 << second);
        const allowTen = !pCount && tenMode !== 'sole' && (h === 5 && !(atD && noAdjTen) ||
          h === 6 && !forbiddenDLeaf && !atD);
        upper.push(isSeven ? 7 + h : allowTen ? 10 : Math.min(9, h + cMax));
      }
      if(second >= 0) upper[second] = 10;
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
        return fixedResidual.every(i=>fits(i,adj[i],10,10-goal(i),8));
      }

      if (!strongest()) return;
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = first; i < 14; i++) {
          if(fixedResidual.includes(i)) continue;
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
      const gBounds = [];
      const soleTen = upper.filter((b) => b === 10).length === 1;
      for (let i = 1; i <= t; i++) {
        const {low, b, g} = profile[i - 1];
        let tighter = g;
        if (b === 6 && !nineFits(i, 6)) tighter = Math.min(tighter, low + 5);
        if (b === 7 && !fits(i, adj[i], 10, low, 5)) tighter = Math.min(tighter, low + 5);
        if (b === 7 && !nineFits(i, 7)) tighter = Math.min(tighter, low + 2);
        if (b === 8 && !fits(i, adj[i], 10, low, 6)) tighter = Math.min(tighter, low + 2);
        if (b === 8 && !nineFits(i, 8)) tighter = Math.min(tighter, low);
        if (b === 8 && low === 6 && soleTen) tighter = Math.min(tighter, low);
        if (knownSeven !== 3) {
          if (b === 9 && !fits(i, adj[i], 10, low, 7)) tighter = Math.min(tighter, low);
          if (b === 8 && low === 6 && upper.filter((value) => value === 10).length === 1
            && upper.slice(first).every((value) => value <= 8)) tighter = Math.min(tighter, low - 1);
        }
        adjustedOrdinary += tighter - g;
        gBounds.push(tighter);
      }
      if (adjustedOrdinary < lowerOrdinary) return;
      counter.ordinaryPass++;

      function markedTenPossible(mark, required, retained, centered, count) {
        const candidates = [];
        for (let i = 0; i < 14; i++) {
          if (i === mark || required & (1 << i) || adj[i] & required) continue;
          candidates.push(i);
        }
        function select(start, mask, missing) {
          if (missing === 0) return fits(mark, mask, 10, retained, centered);
          for (let i = start; i <= candidates.length - missing; i++) {
            const node = candidates[i];
            if (!(adj[node] & mask) && select(i + 1, mask | (1 << node), missing - 1)) return true;
          }
          return false;
        }
        return select(0, required, count);
      }

      for (let z = first; z < first + knownSeven; z++) {
        if (!adj[z]) continue;
        const mate = bits(adj[z])[0];
        if (mate < 1 || mate > t) continue;
        const {b, low} = profile[mate - 1];
        if (b === 9 && !markedTenPossible(z, 1 << mate, 5, 4, 3)) return;
        if (b === 8 && (low === 6 || !Array.from({length: 3}, (_, gain) => gain)
          .some((gain) => markedTenPossible(mate, adj[mate], low, 6, gain)))) {
          if (!markedTenPossible(z, 1 << mate, 5, 4, 3)) return;
        }
      }
      if (allLeaves) {
        let changedLeafGrade = false;
        for (let z = first; z < first + knownSeven; z++) {
          if (!adj[z]) continue;
          const mate = bits(adj[z])[0];
          if (mate < first || markedTenPossible(z, 1 << mate, 5, 4, 3)) continue;
          if (mate < first + knownSeven) return;
          const original = upper[mate];
          if (upper[mate] >= 9) upper[mate] = 8;
          if (upper[mate] === 8 && ![0, 1, 2].some((gain) =>
            markedTenPossible(mate, adj[mate], 8 - hh[mate], 6, gain))) upper[mate] = 7;
          if (upper[mate] < Math.max(6, hh[mate])) return;
          changedLeafGrade ||= original !== upper[mate];
        }
        if (changedLeafGrade && !strongest()) return;
      }
      if (shortBare) {
        function shortBareCanGrow(hub, order) {
          const original = adj[hub];
          const universe = (1 << 14) - 1;
          const failed = new Set();
          function reachable(n, support, retainedLow) {
            const state = (n * 8 + retainedLow) * (1 << 14) + support;
            if (failed.has(state)) return false;
            if (n >= 9) {
              const centered = Math.max(0, retainedLow + pop(support & original) - 2);
              if (fits(hub, support, n, retainedLow, centered)) return true;
              if (n === 10) {
                failed.add(state);
                return false;
              }
            }
            const candidates = bits(universe ^ (support | 1 << hub));
            function advance(kept, r, maxAdded) {
              if (reachable(n + 1, kept, r)) return true;
              const previous = [];
              for (const i of candidates) {
                if (adj[i] & kept) continue;
                const next = kept | 1 << i;
                if (reachable(n + 1, next, r)) return true;
                if (maxAdded === 2 && previous.some((j) => !(adj[i] & 1 << j) && reachable(n + 1, next | 1 << j, r))) return true;
                previous.push(i);
              }
              return false;
            }
            if (advance(support, retainedLow, 1)) return true;
            if (n > pop(support) && advance(support, Math.max(0, retainedLow - 1), 2)) return true;
            if (bits(support).some((i) => advance(support ^ 1 << i, retainedLow, 2))) return true;
            failed.add(state);
            return false;
          }
          return reachable(order, original, order - hh[hub]);
        }

        let changed = true;
        while (changed) {
          changed = false;
          for (let i = 0; i < 14; i++) {
            const grade = upper[i];
            const passes = grade === 10 ? fits(i, adj[i], 10, lowAt(i), 8) : grade === 9 ? nineFits(i) :
              grade < 7 || shortBareCanGrow(i, grade);
            if (passes) continue;
            if (i < first + knownSeven || fixedResidual.includes(i) || grade <= Math.max(6, hh[i])) return;
            upper[i]--;
            changed = true;
          }
        }
      }
      if (sevenLowMark) {
        for (let mark = first; mark < first + knownSeven; mark++) {
          function search(n, r, minSelected, maxSelected) {
            function add(mask, bottom, selected) {
              if (selected >= minSelected && fits(mark, mask, n, r, r + pop(adj[mark] & mask) - 2)) return true;
              if (selected === maxSelected) return false;
              for (let i = bottom; i < 14; i++) {
                if (i !== mark && !(adj[i] & mask) && add(mask | 1 << i, i + 1, selected + 1)) return true;
              }
              return false;
            }
            return add(0, 0, 0);
          }
          if (!search(9, 5, 2, 2) && !search(10, 4, 3, 4)) return;
        }
      }
      counter.privatePass++;
      if (refine && !ordinaryRefinement()) return;
      counter.survivors++;
      if (dump || examples.length < 20) examples.push({profile: profile.map(({b, low}) => [b, low]), rows: [...rows], adj: [...adj], upper, ordinary: adjustedOrdinary});

      function ordinaryRefinement() {
        const h = adj.map(pop);
        const exact = (i) => i <= t || i < first + knownSeven || fixedResidual.includes(i);
        const noBareObstruction = (i, j) => i !== j && !(adj[i] & (1 << j)) && !(adj[i] & adj[j]);
        const highExtraCandidates = (i) => bits((1 << 14) - 1).filter((j) => j !== 0 && !fixedResidual.includes(j)
          && !(i <= t && j <= t) && noBareObstruction(i, j));
        const pureNine = upper.map((b, i) => {
          if (b < 9 || h[i] < 3 || h[i] > 9) return false;
          const low = 9 - h[i];
          if (low === 6) return true;
          if (low !== 5 && fits(i, adj[i], 10, low, 7)) return false;
          const candidates = highExtraCandidates(i);
          return !candidates.some((j, pos) => candidates.slice(pos + 1).some((k) => noBareObstruction(j, k)
            && !(j <= t && k <= t)));
        });
        const tenCount = upper.filter((b) => b === 10).length;
        const exactPure = new Set();

        function minIntrinsic(b, i) {
          if(strongX&&exactPure.has(i)) return 14-b;
          if (b === 10) return 4;
          if (b === 9) return pureNine[i] ? 5 : 2;
          if (b === 8 && h[i] === 2 && (strongX || tenCount <= 2)) return 3;
          return 0;
        }
        const lowSlotCache = new Map();
        function noPrivatePair(i,support) {
          const id=i*(1<<14)+support;
          if(lowSlotCache.has(id)) return lowSlotCache.get(id);
          const possible=highExtraCandidates(i).filter(j=>!(support&1<<j)&&!(adj[j]&support)&&!exactPure.has(j));
          const none=!possible.some((j,k)=>possible.slice(k+1).some(m=>noBareObstruction(j,m)&&!(j<=t&&m<=t)));
          lowSlotCache.set(id,none);
          return none;
        }
        function extraMissingSlot(b,i,support) {
          if(!strongX || exactPure.has(i) || b===10 || b===9&&pureNine[i]) return 0;
          const low = b - h[i];
          const lowGood = b===9 && (low>=5 || !fits(i,adj[i],10,low,7)) ||
            b===8 && low===6 && capX && !!((adj[0]|(second>=0?adj[second]:0))&1<<i);
          return lowGood && noPrivatePair(i,support) ? 1 : 0;
        }

        function ordinaryFits(mark, support, n, retained, centerBare, centerOrdinary, extraHigh = -1) {
          const selected = bits(support);
          const floor = n === 9 ? 52 : 63;
          let raw = 5 * (n - selected.length), deficit = 0;
          const choices = [];
          for (const i of selected) {
            let b = upper[i];
            if (i === extraHigh) {
              b = Math.min(9, b);
              if (b === 9 && pureNine[i]) b = 8;
              if (exact(i) && b !== upper[i]) return false;
            }
            raw += b;
            deficit += 7 + h[i] - b;
            choices.push([i, b]);
          }
          let excess = centerBare;
          for (let i = 0; i < 14; i++) {
            if (i === mark || support & (1 << i)) continue;
            const d = pop(adj[i] & support);
            excess += Math.max(0, d - 2);
            deficit += Math.max(0, 2 - d);
          }
          const maxLoss = Math.min(raw - excess - floor, 5 * n + 28 - retained - deficit - floor);
          if (maxLoss < 0) return false;
          const budget = (n === 9 ? 19 : 36) - (excess + centerOrdinary - centerBare);
          if (budget < 0) return false;
          function choose(j, loss, cost) {
            if (cost > budget) return false;
            if (j === choices.length) return true;
            const [i, b] = choices[j];
            const min = exact(i) ? upper[i] : Math.max(6, h[i], b - maxLoss + loss);
            for (let actual = b; actual >= min; actual--) {
              if (choose(j + 1, loss + b - actual,
                cost + minIntrinsic(actual, i) + extraMissingSlot(actual,i,support))) return true;
            }
            return false;
          }
          return choose(0, 0, 0);
        }

        function extendedNine(mark, bare, low, extra = -1) {
          const original = adj[mark] | (extra < 0 ? 0 : 1 << extra);
          if (ordinaryFits(mark, original, 9, low, bare - 2, 7, extra)) return true;
          const test = (kept, r, bareE, ordinaryE, add) => {
            if (ordinaryFits(mark, kept, 10, r, bareE, ordinaryE, extra)) return true;
            const candidates = [];
            for (let i = 0; i < 14; i++) {
              if (i === mark || original & (1 << i) || adj[i] & kept) continue;
              const support = kept | (1 << i);
              if (ordinaryFits(mark, support, 10, r, bareE, ordinaryE, extra)) return true;
              if (add === 2 && candidates.some((j) => !(adj[i] & (1 << j)) && ordinaryFits(mark, support | (1 << j), 10, r, bareE, ordinaryE, extra))) return true;
              candidates.push(i);
            }
            return false;
          };
          if (pop(original) < 9 && test(original, Math.max(0, low - 1), bare - 3, 6, 2)) return true;
          for (const i of bits(original)) if (test(original ^ (1 << i), low, bare - 3, 6, 2)) return true;
          return test(original, low, bare - 2, 7, 1);
        }

        for (let i = 1; i <= t; i++) {
          const {low, b} = profile[i - 1];
          const old = gBounds[i - 1];
          let bound = old;
          if (b === 6 && !extendedNine(i, 6, low)) bound = Math.min(bound, low + 5);
          if (b === 7 && !ordinaryFits(i, adj[i], 10, low, 5, 8)) bound = Math.min(bound, low + 5);
          if (b === 7 && !extendedNine(i, 7, low)) bound = Math.min(bound, low + 2);
          if (b === 8 && !ordinaryFits(i, adj[i], 10, low, 6, 8)) bound = Math.min(bound, low + 2);
          if (b === 8 && !extendedNine(i, 8, low)) bound = Math.min(bound, low);
          if (b === 10 || b === 9 && pureNine[i]) exactPure.add(i);
          if (b === 9 && pureNine[i]) bound = Math.min(bound, low - 1);
          if (b === 8 && bound <= low) {
            const choices = highExtraCandidates(i).filter((j) => extendedNine(i, 8, low, j));
            if (!choices.some((j, index) => choices.slice(index + 1).some((k) => noBareObstruction(j, k)))) {
              bound = Math.min(bound, low - 1);
              exactPure.add(i);
            }
          }
          if (bound < low) exactPure.add(i);
          adjustedOrdinary += bound - old;
          gBounds[i - 1] = bound;
          if (adjustedOrdinary < lowerOrdinary) return false;
        }
        if (stronger) {
          let ordinaryIntrinsic = 0, cap = 0, unmarkedExcess = 0;
          for (let w = first; w < 14; w++) {
            const bare = pop(adj[w] & adj[0]);
            const possible = highExtraCandidates(w).filter((i) => i >= 1 && i <= t && !exactPure.has(i)).length;
            cap += Math.min(2, bare + possible);
            unmarkedExcess += Math.max(0, bare - 2);
          }
          let extraRestrictedSlots = 0;
          if (privatePairs) {
            const eligible = [];
            for (let i = 1; i <= t; i++) {
              if (!exactPure.has(i) && gBounds[i - 1] === profile[i - 1].low) eligible.push(i);
            }
            const zero = bits(((1 << w) - 1) << first).filter((i) => !(adj[i] & adj[0]));
            let pairAllowance = 0;
            if (zero.length === 2 && noBareObstruction(zero[0], zero[1]) &&
              eligible.some(i => zero.every(j => noBareObstruction(i, j)))) pairAllowance = 1;
            extraRestrictedSlots = Math.max(0, eligible.length - pairAllowance);
          }
          if (adjustedOrdinary - extraRestrictedSlots < 14 * t - 54 + 2 * w - cap) return false;
          for (let i = 1; i <= t; i++) {
            const maxExtra = strongX&&profile[i-1].b===8&&h[i]===2?2:13;
            const extra = exactPure.has(i) ? 0 : Math.min(maxExtra,highExtraCandidates(i).length);
            ordinaryIntrinsic += Math.max(0, 13 - gBounds[i - 1] - h[i] - extra);
            const {b, low} = profile[i - 1];
            if (b === 9 && !extendedNine(i, 9, low)) return false;
            if (b === 10 && !ordinaryFits(i, adj[i], 10, low, 8, 8)) return false;
          }
          if (ordinaryIntrinsic + extraRestrictedSlots + 8 + unmarkedExcess > 36) return false;
        }
        return ordinaryFits(0, adj[0], 10, c, 8, 8) &&
          fixedResidual.every(i=>ordinaryFits(i,adj[i],10,10-goal(i),8,8));
      }
    }

    function extend(index, independentLow = -1, independentHigh = -1) {
      if(!canCompleteMarks(index))return;
      if (requiredSpokeTerminals && spokeTerminalOptions.some(([low,high]) => !(low & independentLow) && !(high & independentHigh))) return;
      if (index === optional.length) return finalized();
      extend(index + 1, independentLow, independentHigh);
      const [i, j] = optional[index];
      if (adj[i] & adj[j]) return;
      if (knownSeven !== null && (i < first + knownSeven && adj[i] || j < first + knownSeven && adj[j])) return;
      adj[i] |= 1 << j;
      adj[j] |= 1 << i;
      extend(index + 1, requiredSpokeTerminals ? independentLow & pairAllowance[index][0] : independentLow,
        requiredSpokeTerminals ? independentHigh & pairAllowance[index][1] : independentHigh);
      adj[i] ^= 1 << j;
      adj[j] ^= 1 << i;
    }
    extend(0);
  }

  const profile = [];
  function collectProfiles(start, eta, k, ordinary) {
    if (profile.length === t) {
      if (etaMark !== null && eta !== etaMark) return;
      if (requiredSpokeTerminals && profile.filter(({b,low}) => b === 9 && low === 6).length < (etaMark === 2 ? 2 : 1)) return;
      if (mateType !== null && !profile.some(({b, low}) => b === 10 && low === mateType)) return;
      if (ordinary < lowerOrdinary || k < 21 - 2 * t + eta) return;
      if(strongX&&eta===0&&profile.filter(({b})=>b===9).length>=5&&!profile.some(({b})=>b===7))return;
      if(pCount===2&&profile.filter(({b})=>b===9).length<3)return;
      counter.profiles++;
      const rows = [];
      function collectGroups(stabilizer) {
        const start = rows.length;
        if (start === t) return testCut(profile, rows, eta, ordinary);
        let end = start + 1;
        while (end < t && profile[end] === profile[start]) end++;
        const candidates = pCount===2&&profile[start].b<9 ? choices[profile[start].k].filter(mask=>!(mask&3)) :
          choices[profile[start].k];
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
      if (eta + cost > Math.min(etaMark ?? 5, 5 - (knownSeven ?? 0))) continue;
      profile.push(kind);
      collectProfiles(i, eta + cost, k + kind.k, ordinary + kind.g);
      profile.pop();
    }
  }
  collectProfiles(0, 0, 0, 0);
  console.log(c, knownSeven, JSON.stringify({counter, examples}));
}

const args = process.argv.slice(2);
const sevenArg = args.find((value) => value.startsWith('--seven='));
const mateArg = args.find((value) => value.startsWith('--mate='));
const etaArg = args.find((value) => value.startsWith('--eta='));
const pCountArg = args.find((value) => value.startsWith('--p-count='));
run(4, sevenArg === undefined ? 4 : Number(sevenArg.slice(8)),
  args.includes('--labeled'), args.includes('--x-cap'), args.includes('--refine'),
  mateArg === undefined ? null : Number(mateArg.slice(7)),
  etaArg === undefined ? null : Number(etaArg.slice(6)),
  args.includes('--strong-refine'), args.includes('--skip-mates'), args.includes('--early'), args.includes('--all-leaves'),
  args.includes('--short-bare'), args.includes('--cut-upper'), args.includes('--dump'), args.includes('--seven-low-mark'),
  args.includes('--private-pairs'),
  args.includes('--second-d') ? 'second-d' : args.includes('--sole-ten') ? 'sole' : 'any',
  args.includes('--no-adjacent-ten'), args.includes('--strong-x'), pCountArg ? Number(pCountArg.slice(10)) : 0,
  args.includes('--spoke-terminals'));
