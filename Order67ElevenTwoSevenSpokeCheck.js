// Marked local-neighborhood screen for thirteen highs and two seven-spoke highs.
function indices(mask) {
  const result = [];
  for (let i = 0; mask; i++, mask >>= 1) if (mask & 1) result.push(i);
  return result;
}

function size(mask) {
  let result = 0;
  for (; mask; mask &= mask - 1) result++;
  return result;
}

function permutations(items) {
  if (!items.length) return [[]];
  return items.flatMap((item, i) => permutations(items.filter((_, j) => i !== j)).map((tail) => [item, ...tail]));
}

function terminalTest(adj, types, hub, support, order, centerExcess) {
  const selected = indices(support);
  let raw = 5 * (order - selected.length);
  for (const i of selected) raw += types[i][0];
  let excess = centerExcess;
  for (let i = 0; i < 13; i++) {
    if (i === hub || support & (1 << i)) continue;
    const degree = size(adj[i] & support);
    excess += Math.max(0, degree - 2);
  }
  const floor = order === 9 ? 52 : 63;
  return raw - excess >= floor;
}

function spokeTest(adj, types, hub, sevenMask) {
  const old = adj[hub];
  if (terminalTest(adj, types, hub, old, 9, 7)) return true;
  const possible = [];
  for (let i = 0; i < 13; i++) {
    const bit = 1 << i;
    if (i !== hub && !(old & bit) && !(adj[i] & old)) possible.push(i);
  }
  for (let i = 0; i < possible.length; i++) for (let j = i + 1; j < possible.length; j++) {
    const u = possible[i];
    const v = possible[j];
    const support = old | (1 << u) | (1 << v);
    if (!(support & sevenMask) || adj[u] & (1 << v)) continue;
    if (terminalTest(adj, types, hub, support, 10, 6)) return true;
  }
  return false;
}

function screen(t) {
  const w = 12 - t;
  const firstColumn = t + 1;
  const secondColumn = t + 2;
  const sevenMask = (1 << firstColumn) | (1 << secondColumn);
  const allMasks = Array.from({length: 1 << w}, (_, i) => i);
  const ordinary = allMasks.filter((mask) => size(mask) <= 2);
  const exceptional = allMasks.filter((mask) => size(mask) <= 3);
  const permutationsOfColumns = permutations(Array.from({length: w - 2}, (_, i) => i + 2))
    .flatMap((rest) => [[0, 1, ...rest], [1, 0, ...rest]]);
  const remaps = permutationsOfColumns.map((permutation) => allMasks.map((mask) =>
    indices(mask).reduce((out, i) => out | (1 << permutation[i]), 0)));
  const cutsSeen = new Set();
  const columnsOf = (rows) => Array.from({length: w}, (_, j) => rows.filter((row) => row & (1 << j)).length);
  const counts = {cuts: 0, completions: 0, spokePass: 0, survivors: 0};

  function tryCut(ordinaryRows, last) {
    const rows = last === null ? [...ordinaryRows] : [...ordinaryRows, last];
    const delta = Number(last !== null);
    const ordinarySum = ordinaryRows.reduce((sum, mask) => sum + [8, 6, 5][size(mask)], 0)
      + (last === null ? 0 : [10, 10, 7, 7][size(last)]);
    if (ordinarySum < 14 * t - 52) return;
    const columns = columnsOf(rows);
    if (columns[0] > 1 || columns[1] > 1 || columns[0] + columns[1] === 0) return;
    if (columns.reduce((sum, d) => sum + Math.min(d, 2), 0) < 21 - 2 * t + delta) return;
    const key = `${ordinaryRows.join(',')}/${last}`;
    if (cutsSeen.has(key)) return;
    for (const remap of remaps) {
      const image = ordinaryRows.map((row) => remap[row]).sort((a, b) => a - b);
      cutsSeen.add(`${image.join(',')}/${last === null ? null : remap[last]}`);
    }
    counts.cuts++;

    const adj = Array(13).fill(0);
    const types = Array(13);
    types[0] = [10, 10 - t];
    for (let i = 0; i < t; i++) {
      const row = rows[i];
      const c = i < ordinaryRows.length ? 6 : 5;
      types[i + 1] = [c + 1 + size(row), c];
      adj[0] |= 1 << (i + 1);
      adj[i + 1] = 1 | (row << firstColumn);
      for (const j of indices(row)) adj[firstColumn + j] |= 1 << (i + 1);
    }
    const possibleEdges = [];
    for (let i = firstColumn; i < 13; i++) for (let j = i + 1; j < 13; j++) {
      if (!(adj[i] & adj[j])) possibleEdges.push([i, j]);
    }
    const spokes = ordinaryRows.flatMap((row, i) => size(row) === 2 ? [i + 1] : []);

    function completion(edge) {
      if (edge < possibleEdges.length) {
        completion(edge + 1);
        const [i, j] = possibleEdges[edge];
        if (adj[i] & adj[j] || (sevenMask & (1 << i)) && adj[i] || (sevenMask & (1 << j)) && adj[j]) return;
        adj[i] ^= 1 << j;
        adj[j] ^= 1 << i;
        completion(edge + 1);
        adj[i] ^= 1 << j;
        adj[j] ^= 1 << i;
        return;
      }
      counts.completions++;
      for (let i = firstColumn; i < 13; i++) {
        const h = size(adj[i]);
        if (sevenMask & (1 << i)) {
          types[i] = [7 + h, 7];
        } else {
          const b = h >= 6 && !(adj[i] & sevenMask) ? 10 : Math.min(9, 6 + h);
          types[i] = [b, b - h];
        }
      }
      if (!spokes.every((hub) => spokeTest(adj, types, hub, sevenMask))) return;
      counts.spokePass++;
      const uniqueDegreeTen = types.slice(firstColumn).every(([b]) => b < 10);
      const hasMarkedPrivateObstruction = indices(sevenMask).some((z) => indices(adj[z]).some((s) => {
        const [b, c] = types[s];
        return s >= 1 && s <= t && c === 6 && b >= 8;
      }));
      if (!uniqueDegreeTen || !hasMarkedPrivateObstruction) counts.survivors++;
    }
    completion(0);
  }

  const rows = [];
  function collect(remaining, start, last) {
    if (remaining === 0) {
      tryCut(rows, last);
      return;
    }
    for (let i = start; i < ordinary.length; i++) {
      rows.push(ordinary[i]);
      collect(remaining - 1, i, last);
      rows.pop();
    }
  }
  collect(t, 0, null);
  for (const last of exceptional) collect(t - 1, 0, last);
  return counts;
}

for (const t of [6, 7]) {
  const counts = screen(t);
  console.log(t, JSON.stringify(counts));
  if (counts.survivors !== 0) process.exitCode = 1;
}
