// Necessary bare high supports for a single eight-spoke high.
const n = 12;
const count = Array(1 << n).fill(0);
for (let mask = 1; mask < count.length; mask++) {
  count[mask] = 1 + count[mask & (mask - 1)];
}
const pairs = Array.from({ length: 32 }, (_, mask) => mask)
  .filter(mask => count[mask] === 2);
let rows = 0, graphs = 0, markings = 0, survivors = 0;

function screen(adj) {
  const forced = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 5);
  let degreeTwo = 0, degreeFour = 0;
  for (let i = 0; i < n; i++) {
    if (count[adj[i]] === 2) degreeTwo |= 1 << i;
    if (count[adj[i]] === 4) degreeFour |= 1 << i;
  }
  const optional = degreeFour & ~forced;
  for (let extra = optional; ; extra = (extra - 1) & optional) {
    const marked = forced | extra;
    markings++;
    let good = true;
    for (let hub = 0; hub < n && good; hub++) {
      if (!(marked & (1 << hub))) continue;
      let found = false;
      for (let other = 0; other < n; other++) {
        if (other === hub || (adj[hub] & (1 << other)) ||
            (adj[hub] & adj[other])) continue;
        const support = adj[hub] | (1 << other);
        if (count[support & marked] !== 3 ||
            count[support & degreeTwo] !== 2) continue;
        if (adj.every((neighbors, i) =>
          i === hub || (support & (1 << i)) ||
          count[support & neighbors] === 2)) {
          found = true;
          break;
        }
      }
      if (!found) good = false;
    }
    if (good) survivors++;
    if (extra === 0) break;
  }
}

function complete(pmark, stack) {
  const crossing = [pmark, ...stack];
  const adj = Array(n).fill(0);
  for (let j = 0; j < 7; j++) {
    adj[5 + j] = crossing[j];
    for (let i = 0; i < 5; i++) {
      if (crossing[j] & (1 << i)) adj[i] |= 1 << (5 + j);
    }
  }
  const options = [];
  for (let i = 6; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (!(crossing[i - 5] & crossing[j - 5])) options.push([i, j]);
    }
  }
  function edges(index) {
    if (index === options.length) {
      graphs++;
      screen(adj);
      return;
    }
    edges(index + 1);
    const [u, v] = options[index];
    if (!(adj[u] & adj[v])) {
      adj[u] |= 1 << v;
      adj[v] |= 1 << u;
      edges(index + 1);
      adj[u] ^= 1 << v;
      adj[v] ^= 1 << u;
    }
  }
  edges(0);
}

function crossingRows(pmark, stack, first, left) {
  if (stack.length === 6) {
    if (left.every(value => value === 0)) {
      rows++;
      complete(pmark, stack);
    }
    return;
  }
  for (let j = first; j < pairs.length; j++) {
    const row = pairs[j];
    const next = left.map((value, i) => value - ((row >> i) & 1));
    if (next.every(value => value >= 0 && value <= 5 - stack.length)) {
      crossingRows(pmark, [...stack, row], j, next);
    }
  }
}

for (const pmark of [30, 23]) {
  const left = [4, 4, 4, 2, 2].map((value, i) =>
    value - ((pmark >> i) & 1));
  crossingRows(pmark, [], 0, left);
}

if (rows !== 31 || graphs !== 3280 || markings !== 17484 || survivors !== 0) {
  throw new Error("Unexpected degree-ten support screen");
}
console.log({ rows, graphs, markings, survivors });
