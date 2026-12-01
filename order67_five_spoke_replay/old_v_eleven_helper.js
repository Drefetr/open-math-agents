"use strict";

const old = [2, 3, 4, 5, 6];
const selected = [7, 8, 9, 10];
const omitted = [11, 12, 13];
const rows = [...old, ...omitted];
const bit = vertex => 1 << vertex;
const positive = value => Math.max(0, value);
const masksBySize = Array.from({length: 5}, () => []);
const members = Array.from({length: 16}, (_, mask) => {
  const columns = [0, 1, 2, 3].filter(column => mask & bit(column));
  masksBySize[columns.length].push(mask);
  return columns;
});

function edge(adj, a, b) {
  adj[a] ^= bit(b);
  adj[b] ^= bit(a);
}

function* completions(adj, optional, position = 0) {
  if (position === optional.length) {
    // The binary writer serializes each record before advancing this iterator.
    yield adj;
    return;
  }
  yield* completions(adj, optional, position + 1);
  const [a, b] = optional[position];
  if (adj[a] & adj[b]) return;
  edge(adj, a, b);
  yield* completions(adj, optional, position + 1);
  edge(adj, a, b);
}

function* projections({high, low, deficit, excess}, counts) {
  // Old rows already receive one bare contact from p. The marked V has
  // no high neighbors in W, so all selected W degrees go into these rows.
  const sizes = Array(rows.length).fill(0);
  const shortage = 5 - deficit;
  const total = high.reduce((sum, degree) => sum + degree, 0);

  function* rowSizes(position, remaining, short, extra) {
    if (position === sizes.length) {
      if (remaining === 0) yield sizes;
      return;
    }
    const base = position < old.length ? 1 : 2;
    const previous = position === 0 || position === old.length ? 0 : sizes[position - 1];
    for (let size = Math.max(base - short, previous);
      size <= Math.min(4, remaining, base + extra); size++) {
      sizes[position] = size;
      yield* rowSizes(position + 1, remaining - size,
        short - positive(base - size), extra - positive(size - base));
    }
  }

  const remaining = high.slice();
  const prefixes = high.map(() => 0);
  const rowMasks = Array(rows.length).fill(0);
  const adj = Array(14).fill(0);
  for (const v of [1, ...old]) edge(adj, 0, v);

  const equivalent = high.map((degree, column) =>
    high.slice(0, column).flatMap((other, earlier) =>
      other === degree && low[earlier] === low[column] ? [earlier] : []));

  function* rowMasksAt(position) {
    if (position === sizes.length) {
      if (remaining.some(Boolean)) return;
      counts.cuts++;
      const optional = old.flatMap(s =>
        omitted.filter(w => !(adj[s] & adj[w])).map(w => [s, w]));
      for (const a of omitted) {
        for (const b of omitted) {
          if (a < b) optional.push([a, b]);
        }
      }
      yield* completions(adj, optional);
      return;
    }

    // A lexicographically minimal row sequence under permitted relabeling
    // has sorted equal-size rows and hits earlier equivalent columns first.
    const sameSize = position > 0 && position !== old.length &&
      sizes[position] === sizes[position - 1];
    const minimum = sameSize ? rowMasks[position - 1] : 0;
    const row = rows[position];
    for (const mask of masksBySize[sizes[position]]) {
      if (mask < minimum) continue;
      const columns = members[mask];
      if (columns.some(column => remaining[column] === 0 ||
        equivalent[column].some(earlier =>
          prefixes[earlier] === prefixes[column] && !(mask & bit(earlier))))) continue;
      rowMasks[position] = mask;
      for (const column of columns) {
        remaining[column]--;
        prefixes[column] ^= bit(position);
        edge(adj, row, selected[column]);
      }
      yield* rowMasksAt(position + 1);
      for (const column of columns) {
        edge(adj, row, selected[column]);
        prefixes[column] ^= bit(position);
        remaining[column]++;
      }
    }
  }

  for (const _ of rowSizes(0, total, shortage, excess)) yield* rowMasksAt(0);
}

module.exports = {projections};
