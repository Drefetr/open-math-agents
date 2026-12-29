"use strict";

// No packages. Run with node check.js. Graphs are labelled from 0.
function requireTrue(ok) {
  if (!ok) throw new Error("failed exhaustive check");
}
function bitCount(mask) {
  let n = 0;
  while (mask) {
    mask &= mask - 1;
    ++n;
  }
  return n;
}
function add(adj, i, j) {
  adj[i] |= 1 << j;
  adj[j] |= 1 << i;
}
function graph(n, mask) {
  const adj = Array(n).fill(0);
  for (let j = 1; j < n; ++j) {
    for (let i = 0; i < j; ++i) {
      if (mask & 1) add(adj, i, j);
      mask >>= 1;
    }
  }
  return adj;
}
function triangleFree(adj) {
  for (let i = 0; i < adj.length; ++i) {
    for (let j = 0; j < i; ++j) {
      if ((adj[i] & (1 << j)) && (adj[j] & adj[i])) return false;
    }
  }
  return true;
}
function independent(adj, mask) {
  for (let i = 0; i < adj.length; ++i) {
    if ((mask & (1 << i)) && (mask & adj[i])) return false;
  }
  return true;
}
// Compute independent ranks on every subset by deleting or including its top bit.
function ranks(adj) {
  const a = [0];
  for (let m = 1; m < (1 << adj.length); ++m) {
    const i = 31 - Math.clz32(m);
    const t = m ^ (1 << i);
    a.push(Math.max(a[t], 1 + a[t & ~adj[i]]));
  }
  return a;
}
const count = {prefix: 0, packing: 0, masks: 0, matching: 0,
               guards: 0, descent: 0, descentSets: 0};

// Check each possible trace with a shared reserve p and shared pair count d.
// Test nonminimal choices too. The paper bound on m is not used to compute cost.
for (let s = 0; s <= 25; ++s) {
  for (let c = s; c <= 40; ++c) {
    for (let k = 0; k <= c; ++k) {
      for (let p = 0; p <= s; ++p) {
        if (p < k - 2 * (c - s)) continue;
        for (let d = 0; p + d <= s; ++d) {
          if (d < k - p - (c - s)) continue;
          const groups = new Set();
          for (let i = p; i < k; ++i) {
            const j = i - p;
            groups.add(j < 2 * d ? Math.floor(j / 2) : j - d);
          }
          requireTrue(groups.size + s <= c);
          ++count.prefix;
        }
      }
    }
  }
}

// Build two triples from each ordered pair of independent positions and
// reserve every possible independent P avoiding their closed neighbourhoods.
// P stays among the old labels. Check all subsets of the six new labels.
// Pairs, singletons and transverse edges occur by restriction.
for (let n = 2; n <= 5; ++n) {
  for (let g = 0; g < (1 << (n * (n - 1) / 2)); ++g) {
    const old = graph(n, g);
    if (!triangleFree(old)) continue;
    const all = (1 << n) - 1;
    const s = ranks(old)[all];
    for (let v = 0; v < n; ++v) {
      for (let w = 0; w < n; ++w) {
        if (v === w || (old[v] & (1 << w))) continue;
        const h = old.concat(Array(6).fill(0));
        for (const [i, t] of [[n, v], [n + 3, w]]) {
          add(h, i, t);
          for (let j = 0; j < n; ++j) if (old[t] & (1 << j)) add(h, i + 1, j);
          add(h, i, i + 2);
          add(h, i + 1, i + 2);
        }
        requireTrue(triangleFree(h));
        const a = ranks(h);
        for (let p = 0; p <= all; ++p) {
          if ((p & ((1 << v) | (1 << w) | old[v] | old[w])) || !independent(old, p)) continue;
          for (const shore of [3, 4]) for (const other of [3, 4]) {
            requireTrue(independent(h, p | ((shore | (other << 3)) << n)));
          }
          ++count.packing;
          for (let m = 0; m < 64; ++m) {
            const charge = Number(!!(m & 7)) + Number(!!(m & 56));
            requireTrue(a[all | (m << n)] <= s + charge);
            ++count.masks;
          }
        }
      }
    }
  }
}

// Compute maximum matching by exhaustive recursion on all pairs of lists
// with zero to five groups each, up to permutation. 1 means a paired group.
function maxOverlaps(a, b) {
  if (!a.length || !b.length) return 0;
  const tail = a.slice(1);
  let best = maxOverlaps(tail, b);
  for (let i = 0; i < b.length; ++i) {
    if (a[0] && b[i]) continue;
    best = Math.max(best, 1 + maxOverlaps(tail, b.slice(0, i).concat(b.slice(i + 1))));
  }
  return best;
}
const lists = [];
for (let m = 0; m <= 5; ++m) {
  for (let j = 0; j <= m; ++j) lists.push(Array(j).fill(1).concat(Array(m - j).fill(0)));
}
for (const a of lists) for (const b of lists) {
  const d = a.concat(b).reduce((x, y) => x + y, 0);
  requireTrue(a.length + b.length - maxOverlaps(a, b) === Math.max(a.length, b.length, d));
  ++count.matching;
}

// Every possible internal graph on Q plus z, and every independent choice
// on the three original guard edges (one per point of Q). The six old
// pair bits and all six bits of the exterior selection are free.
// Checks precisely the forced-colour step, not existence of a Folkman graph.
const allowed = [];
for (let g = 0; g < 64; ++g) {
  const j = graph(4, g);
  const h = j.concat(Array(6).fill(0));
  for (let x = 0; x < 3; ++x) {
    const i = 4 + 2 * x;
    add(h, i, i + 1);
    add(h, i, x);
    add(h, i, 3);
  }
  const ok = triangleFree(h) && ranks(h)[1023] <= 6;
  requireTrue(ok === (g >= 1 && g <= 6));
  if (ok) allowed.push(g);
  ++count.guards;
}
requireTrue(allowed.length === 6);

// Check site descent by directly listing every feasible independent-site
// selection against all allowed old trace sizes, for three sites and
// three remaining contact labels. An omission bit makes that contact
// available. The hit mask describes which site rows meet the old trace.
for (let code = 0; code < 512; ++code) {
  const omit = [code & 7, (code >> 3) & 7, code >> 6];
  for (let y = 1; y <= 2; ++y) {
    let ok = true;
    for (let j = 1; j < 8; ++j) {
      let common = 7;
      for (let i = 0; i < 3; ++i) if (j & (1 << i)) common &= omit[i];
      if (common && bitCount(j) + bitCount(common) > y) ok = false;
    }
    if (!ok) continue;
    ++count.descent;
    for (let r = 0; r <= 6; ++r) for (let hits = 0; hits < 8; ++hits) {
      if (bitCount(hits) < 3 - y - r) continue;
      for (let j = 1; j < 8; ++j) for (let x = 0; x < 8; ++x) {
        if (j & hits) continue;
        let feasible = true;
        for (let i = 0; i < 3; ++i) if ((j & (1 << i)) && (x & ~omit[i])) feasible = false;
        if (!feasible) continue;
        requireTrue(bitCount(j) + bitCount(x) <= y + r);
        ++count.descentSets;
      }
    }
  }
}
console.log(JSON.stringify(count));
