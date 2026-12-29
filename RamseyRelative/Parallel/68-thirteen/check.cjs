"use strict";

// Independent finite control. Lean never imports its output.
const fs = require("node:fs");
const source = fs.readFileSync(__dirname + "/Fifteen.lean", "utf8");
const assert = (ok, message) => { if (!ok) throw new Error(message); };
const V = Array.from({length: 15}, (_, i) => i);
const edges = V.map(() => new Set());
function add(i, j) {
  assert(i !== j && !edges[i].has(j), "invalid edge");
  edges[i].add(j);
  edges[j].add(i);
}

// Reconstruct from 54 §1, independently of the row representation in Lean.
for (const [i, j] of "05 52 23 36 60 14".split(" ")) add(+i, +j);
"01 024 345 156 012 34 135 246".split(" ").forEach((word, i) => {
  for (const d of word) add(7 + i, +d);
});
for (const [i, j] of "01 03 12 20 31".split(" ")) add(7 + (+i), 11 + (+j));

const rows = Array.from(source.matchAll(/^  \| (\d+) => (\[[\d, ]+\])$/gm));
assert(rows.length === V.length, "Lean neighbourhood table");
for (const i of V) {
  const row = [...edges[i]].sort((a, b) => a - b);
  assert(+rows[i][1] === i &&
         JSON.stringify(row) === JSON.stringify(JSON.parse(rows[i][2])), "row " + i);
}

// Bits U,V,R,S belong to the exterior rows. Site 6 has no contacts.
const mark = [4,4,4,8,8,8,0,1,1,1,1,2,2,2,2];
const parts = source.split("def siteClass ")[1].split("def OmitsClass")[0];
const decisions = [...parts.replace(/\s+/g, " ").matchAll(/if i\.val ([<=]) (\d+) then \.(\w+) else/g)];
const codes = {p: 1, q: 2, r: 4, s: 8, solo: 0};
const fallback = parts.trim().match(/else \.(\w+)$/)[1];
for (const i of V) {
  const rule = decisions.find(([, op, n]) => op === "<" ? i < +n : i === +n);
  assert(codes[rule ? rule[3] : fallback] === mark[i], "class " + i);
}
let degreeSum = 0;
for (const i of V) for (const j of edges[i]) {
  degreeSum++;
  assert(i !== j && edges[j].has(i), "host");
  assert((mark[i] & mark[j]) === 0, "same class");
  for (const k of edges[j]) assert(!edges[k].has(i), "triangle");
}
for (const [i, j] of [[7,0],[0,11],[11,1],[1,7]]) assert(edges[i].has(j), "square");
console.log("MATCH rows 0..14, edges", degreeSum / 2);
console.log("PASS simple, triangle-free, independent classes, square 7 0 11 1");

const histogram = [];
const best = Array.from({length: 16}, () => []);
for (let mask = 0; mask < 1 << 15; mask++) {
  const chosen = V.filter(i => mask & (1 << i));
  if (chosen.some(i => chosen.some(j => edges[i].has(j)))) continue;
  const n = chosen.length;
  histogram[n] = (histogram[n] || 0) + 1;
  const used = chosen.reduce((a, i) => a | mark[i], 0);
  for (let hit = 0; hit < 16; hit++)
    if (!(hit & used) && best[hit].length < n) best[hit] = chosen;
}
console.log("PASS 32768 subsets, counts by size", histogram.join(" "));
for (let hit = 0; hit < 16; hit++) {
  const refill = (hit & 3) === 3 ? 0 : ((hit & 3) || (hit & 12) === 12) ? 1 : 2;
  assert(best[hit].length <= 3 + refill, "exterior pattern " + hit);
}
console.log("PASS 16 hit masks in UVRS bit order (U low), maxima", best.map(x => x.length).join(" "));

// Compare the exclude/include recursion with brute force.
// For each lowered bound require both a rejection and a concrete witness.
function test(fuel, cap, xs) {
  if (!xs.length) return true;
  if (!fuel || !cap) return false;
  const [x, ...rest] = xs;
  return rest.length < cap ||
    (test(fuel - 1, cap, rest) &&
     test(fuel - 1, cap - 1, rest.filter(y => !edges[x].has(y))));
}
for (const [name, hit, q] of [["W",3,3], ["L-P",1,4], ["L-Q",2,4],
                               ["L-(R0+S0)",12,4], ["L",0,5]]) {
  const xs = V.filter(i => !(hit & mark[i]));
  assert(best[hit].length === q && test(15, q, xs), name);
  assert(!test(15, q - 1, xs), "lowered cap accepted on " + name);
  console.log(name, "max", q, "REJECT", q - 1, "witness", best[hit].join(" "));
}
