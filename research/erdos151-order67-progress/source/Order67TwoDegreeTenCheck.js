// Necessary-condition replay for exactly two bare-degree-ten highs, allowing seven low bare neighbors outside the two hub neighborhoods.
const independenceElevenWithoutSevenSpokes = process.argv.includes("--independence-eleven");
const independenceEleven = independenceElevenWithoutSevenSpokes ||
  process.argv.includes("--independence-eleven-seven-spoke");

function triangleFreeRepresentatives(size) {
  const edges = [];
  const pairBit = Array.from({length:size}, () => new Array(size).fill(0));
  for(let u=0;u<size;u++)for(let v=u+1;v<size;v++){
    pairBit[u][v]=pairBit[v][u]=1<<edges.length;
    edges.push([u,v]);
  }
  const triangles=[];
  for(let u=0;u<size;u++)for(let v=u+1;v<size;v++)for(let w=v+1;w<size;w++){
    triangles.push(pairBit[u][v]|pairBit[v][w]|pairBit[w][u]);
  }
  const permutations=[];
  function permute(p, used) {
    if(p.length===size){permutations.push(p.slice());return;}
    for(let v=0;v<size;v++)if(!(used&(1<<v))){
      p.push(v);permute(p, used|(1<<v));p.pop();
    }
  }
  permute([],0);
  const seen = new Uint8Array(1<<edges.length);
  const representatives=[];
  for(let graph=0;graph<seen.length;graph++){
    if(seen[graph]||triangles.some(t=>(t&graph)===t))continue;
    const present=edges.filter((_,i)=>graph&(1<<i));
    const neighbors=new Array(size).fill(0);
    for(const [u,v] of present){neighbors[u]|=1<<v;neighbors[v]|=1<<u;}
    representatives.push(neighbors);
    for(const p of permutations){
      let image=0;
      for(const [u,v] of present)image|=pairBit[p[u]][p[v]];
      seen[image]=1;
    }
  }
  return representatives;
}


const highCount = 13;
const fullMask = (1 << highCount) - 1;
const p = highCount - 1;
const pBit = 1 << p;
const popcount = Array.from({length: fullMask + 1}, (_, m) => m.toString(2).replaceAll("0", "").length);
const vertices = Array.from({length: fullMask + 1}, (_, m) =>
  Array.from({length: highCount}, (_, v) => v).filter(v => m & (1 << v))
);

function independentMasks(adjacency) {
  const bySize = Array.from({length: adjacency.length + 1}, () => []);
  for (let mask = 0; mask < 1 << adjacency.length; mask++) {
    if (vertices[mask].every(v => !(adjacency[v] & mask))) {
      bySize[popcount[mask]].push(mask);
    }
  }
  return bySize;
}

function upperBounds(allowExtraLowAtSixEight) {
  return [
    [6, 0, 8], [6, 1, allowExtraLowAtSixEight ? 8 : 6], [6, 2, 5],
    [5, 0, 10], [5, 1, 10], [5, 2, 7], [5, 3, 5],
    [4, 1, 11], [4, 2, 9], [4, 3, 6], [4, 4, 6],
    [3, 2, 10], [3, 3, 9], [3, 4, 8], [3, 5, 5]
  ];
}

function runCase(cP, cQ, adjacent) {
  const markedObstruction = !adjacent && cP === 3 && cQ === 4;
  const allowExtraLowAtSixEight = !adjacent && cP + cQ > 7;
  const types = upperBounds(allowExtraLowAtSixEight);
  const typeBound = new Map(types.map(([c, a, l]) => [c + ":" + a, l]));
  const rowCount = (adjacent ? 9 : 10) - cP;
  const orderW = cP + 2;
  const rowMask = (1 << rowCount) - 1;
  const ordinaryP = 14 * (10 - cP) - 52;
  const ordinaryQ = 14 * (10 - cQ) - 52;
  const counts = {rowAssignments: 0, optimisticQ: 0, degreeAssignments: 0, ordinary: 0, survivors: 0};
  const A = new Array(highCount);
  const b = new Array(highCount);
  const c = new Array(highCount);
  const low = new Array(highCount);
  const ordinary = new Array(highCount);
  b[p] = 10;
  c[p] = cP;
  low[p] = cP - 1;

  function highExcess(mask, center) {
    let excess = 0;
    for (const v of vertices[fullMask & ~mask & ~(1 << center)]) {
      excess += Math.max(0, popcount[A[v] & mask] - 2);
    }
    return excess;
  }

  function bareSum(mask) {
    return vertices[mask].reduce((sum, v) => sum + b[v], 0);
  }

  function eligibleHighs(old, retained, center) {
    let mask = fullMask & ~old & ~(1 << center);
    for (const v of vertices[retained]) {
      mask &= ~A[v];
    }
    return mask;
  }

  function canAddTwoToBareHighs(center, target) {
    const old = A[center];
    const open = eligibleHighs(old, old, center);
    for (const u of vertices[open]) {
      for (const v of vertices[open]) {
        if (u >= v || (A[u] & (1 << v))) continue;
        const support = old | (1 << u) | (1 << v);
        if (bareSum(support) - highExcess(support, center) >= target) return true;
      }
    }
    return false;
  }

  function mayHaveExtraPair(center, qBit) {
    const old = A[center];
    const candidates = vertices[fullMask & ~old & ~(pBit | qBit | (1 << center))]
      .filter(v => !(A[v] & old) && !(b[v] === 9 && c[v] === 6));
    return candidates.some(u => candidates.some(v =>
      u < v && !(A[u] & (1 << v)) && !(A[u] & A[v])
    ));
  }

  function canHaveTenSuccessor(center) {
    const old = A[center];
    for (const dropped of [-1, ...vertices[old]]) {
      const retained = dropped < 0 ? old : old ^ (1 << dropped);
      const open = eligibleHighs(old, retained, center);
      function pays(support) {
        const t = popcount[support];
        return t >= 5 && t <= 10 && bareSum(support) - highExcess(support, center) >= 19 + 5 * t;
      }
      if (pays(retained)) return true;
      for (const u of vertices[open]) {
        const first = retained | (1 << u);
        if (pays(first)) return true;
        for (const v of vertices[open]) {
          if (u < v && !(A[u] & (1 << v)) && pays(first | (1 << v))) return true;
        }
      }
    }
    return false;
  }

  for (const wGraph of triangleFreeRepresentatives(orderW)) {
    const independent = independentMasks(wGraph);
    const marks = adjacent ? independent[9 - cQ] : vertices[(1 << orderW) - 1].map(w => 1 << w);
    for (const mark of marks) {
      const qW = adjacent ? -1 : vertices[mark][0];
      const q = adjacent ? p - 1 : rowCount + qW;
      const qBit = 1 << q;
      const overlap = adjacent ? -1 : 10 - cQ - popcount[wGraph[qW]];
      if (!adjacent && (overlap < 20 - cP - cQ - 11 || overlap > (markedObstruction ? 5 : 6))) continue;
      const sP = rowMask | (adjacent ? qBit : 0);
      A[p] = sP;
      if (adjacent) A[q] = pBit | (mark << rowCount);
      b[q] = 10;
      c[q] = cQ;
      low[q] = cQ - 1;
      const wUnmarked = vertices[(1 << orderW) - 1]
        .filter(w => adjacent || w !== qW).map(w => rowCount + w);
      const selectedTypes = new Array(rowCount);
      const rows = new Array(rowCount);
      const cols = vertices[(1 << orderW) - 1].map(w => Number(adjacent && Boolean(mark & (1 << w))));

      function inspectRows() {
        counts.rowAssignments++;
        for (let s = 0; s < rowCount; s++) {
          A[s] = pBit | (rows[s] << rowCount);
          c[s] = types[selectedTypes[s]][0];
          b[s] = 1 + c[s] + popcount[rows[s]];
        }
        for (let w = 0; w < orderW; w++) {
          A[rowCount + w] = (wGraph[w] << rowCount) | (adjacent && (mark & (1 << w)) ? qBit : 0);
          for (let s = 0; s < rowCount; s++) {
            if (rows[s] & (1 << w)) A[rowCount + w] |= 1 << s;
          }
        }
        const sQ = A[q];
        const minQ = 63 + 8 + highExcess(sQ, q) - 5 * cQ;
        function maxBareDegree(v) {
          const d = popcount[A[v]];
          const sevenAllowed = !independenceElevenWithoutSevenSpokes && !(sQ & (1 << v)) && d <= 1;
          return Math.min(9, d + (sevenAllowed ? 7 : 6));
        }
        for (const u of wUnmarked) {
          b[u] = maxBareDegree(u);
          c[u] = b[u] - popcount[A[u]];
        }
        if (bareSum(sQ) < minQ || vertices[sQ].reduce((sum, v) => sum + 6 - c[v], 0) > 3) return;
        counts.optimisticQ++;

        function assignDegrees(i, deficitQ) {
          if (i < wUnmarked.length) {
            const v = wUnmarked[i];
            const d = popcount[A[v]];
            for (let bv = Math.max(6, d); bv <= maxBareDegree(v); bv++) {
              const cv = bv - d;
              const next = deficitQ + ((sQ & (1 << v)) ? 6 - cv : 0);
              if (next > 3) continue;
              b[v] = bv;
              c[v] = cv;
              assignDegrees(i + 1, next);
            }
            return;
          }
          if (bareSum(sQ) < minQ) return;
          counts.degreeAssignments++;

          for (let v = 0; v < highCount; v++) {
            if (v === p || v === q) {
              ordinary[v] = 9;
              continue;
            }
            ordinary[v] = b[v] === 9 ? (c[v] === 6 ? 8 : 11) : b[v] === 8 && c[v] === 6 ? 10 : 13;
            if (!(A[v] & (pBit | qBit))) continue;
            const k = popcount[A[v]] - 1;
            low[v] = typeBound.get(c[v] + ":" + k);
            if (low[v] === undefined) return;
            const sixEight = c[v] === 6 && b[v] === 8;
            if (allowExtraLowAtSixEight && sixEight && !canAddTwoToBareHighs(v, 38)) low[v] = 6;
            if ((sixEight && low[v] === 6) || (c[v] === 5 && b[v] === 9)) {
              if (!mayHaveExtraPair(v, qBit)) {
                low[v]--;
                ordinary[v] = b[v] - 1;
              }
            }
            if (c[v] === 5 && b[v] === 7 && !canAddTwoToBareHighs(v, 37)) low[v] = 7;
          }
          if (vertices[sP].reduce((sum, v) => sum + low[v], 0) < ordinaryP ||
              vertices[sQ].reduce((sum, v) => sum + low[v], 0) < ordinaryQ) return;
          counts.ordinary++;

          if (markedObstruction) {
            const D = fullMask & ~(sP | sQ | pBit | qBit);
            if (overlap === 3 && popcount[D] === 1) {
              const [x] = vertices[D];
              if (c[x] === 6 && b[x] === 9 &&
                  vertices[sP & sQ & A[x]].some(v => c[v] === 6 && b[v] === 9)) return;
            }
          } else {
            for (let v = 0; v < highCount; v++) {
              // With at most three old lows, the generic chain may reach eleven.
              if (b[v] !== 9 || (independenceEleven && c[v] <= 3)) continue;
              const old = A[v];
              const E = highExcess(old, v);
              const canBeLocal = 5 * c[v] + bareSum(old) - 7 - E >= 52 &&
                vertices[old].reduce((sum, u) => sum + ordinary[u], 0) >= 105 + E - 13 * c[v];
              if (!canBeLocal && !canHaveTenSuccessor(v)) return;
            }
          }
          counts.survivors++;
        }
        const fixedDeficit = vertices[sQ].filter(v => !wUnmarked.includes(v))
          .reduce((sum, v) => sum + 6 - c[v], 0);
        assignDegrees(0, fixedDeficit);
      }

      function chooseRows(index, excess, qCount, totalCross, minimum, maxBare) {
        if (index === rowCount) {
          if (adjacent || qCount === overlap) inspectRows();
          return;
        }
        for (const R of independent[types[selectedTypes[index]][1]]) {
          if (index && selectedTypes[index] === selectedTypes[index - 1] && R < rows[index - 1]) continue;
          const nextQ = qCount + Number(Boolean(R & mark));
          if (!adjacent && (nextQ > overlap || nextQ + rowCount - index - 1 < overlap)) continue;
          const nextExcess = excess + vertices[R].filter(w => cols[w] >= 2).length;
          if (totalCross - nextExcess < minimum || maxBare - nextExcess < 63) continue;
          rows[index] = R;
          for (const w of vertices[R]) cols[w]++;
          chooseRows(index + 1, nextExcess, nextQ, totalCross, minimum, maxBare);
          for (const w of vertices[R]) cols[w]--;
        }
      }

      function chooseTypes(index, first, delta, totalCross, totalLow, highBare) {
        if (index === rowCount) {
          const minimum = 2 * cP + 1 + delta;
          const requiredCross = minimum + (adjacent ? 0 : Math.max(0, overlap - 2));
          const maxBare = 5 * cP + highBare - 8;
          if (totalCross >= requiredCross && totalLow >= ordinaryP && maxBare >= 63) {
            chooseRows(0, 0, 0, totalCross, minimum, maxBare);
          }
          return;
        }
        for (let t = first; t < types.length; t++) {
          const [cv, k, l] = types[t];
          const bv = 1 + cv + k;
          if (adjacent && cP === 5 && bv !== 9) continue;
          const next = delta + 6 - cv;
          if (next > 3) continue;
          selectedTypes[index] = t;
          chooseTypes(index + 1, t, next, totalCross + k, totalLow + l, highBare + bv);
        }
      }

      chooseTypes(0, 0, adjacent ? 6 - cQ : 0, adjacent ? popcount[mark] : 0, adjacent ? cQ - 1 : 0, adjacent ? 10 : 0);
    }
  }
  return {cP, cQ, adjacent, ...counts};
}

for (const [cP, cQ, adjacent] of [[3, 4, false], [4, 4, false], [4, 4, true], [5, 4, true], [5, 5, true]]) {
  const result = runCase(cP, cQ, adjacent);
  console.log(JSON.stringify(result));
  if (result.survivors !== 0) throw new Error("Surviving candidate");
}
