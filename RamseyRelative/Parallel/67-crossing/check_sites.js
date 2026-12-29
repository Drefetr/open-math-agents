// Run with node check_sites.js. No packages or graph data are required.
// The labels are positions in the row lists of README.md, starting at 0.
// Only the finite site graphs are checked. Exterior hits are paper arguments.
"use strict";

function check(name, n, edgeList, maximalList) {
  function insist(test, why) {
    if (!test) throw Error(name + " " + why);
  }
  const vertices = Array.from({length:n}, (_, i) => i);
  const edges = edgeList.split(" ").map(e => Array.from(e, Number));
  const has = (u, v) => edges.some(([a,b]) =>
    (a === u && b === v) || (a === v && b === u));
  for (const [a,b] of edges) {
    insist(a < b && b < n, "bad edge");
    for (const v of vertices) insist(!(has(a,v) && has(b,v)), "triangle");
  }

  // First enumeration. Test every subset against the edge list.
  const masks = [];
  for (let m=0; m < (1<<n); m++) {
    if (!edges.some(([a,b]) => ((m>>a)&1) && ((m>>b)&1))) masks.push(m);
  }
  const maximal = masks.filter(m =>
    !masks.some(t => m !== t && (m & t) === m));
  const names = maximal.map(m => vertices.filter(i => (m>>i)&1).join(""));
  const normal = a => a.slice().sort().join(" ");
  insist(normal(names) === normal(maximalList.split(" ")), "wrong maximal list");

  // Second enumeration. Branch on an uncovered edge to generate the
  // minimal vertex covers, then take complements.
  const answers = new Set();
  function covers(s) {
    const missing = edges.find(pair => !pair.some(v => s.has(v)));
    if (missing) {
      for (const v of missing) covers(new Set([...s, v]));
      return;
    }
    if ([...s].every(v => vertices.some(w => !s.has(w) && has(v,w)))) {
      answers.add(vertices.filter(v => !s.has(v)).join(""));
    }
  }
  covers(new Set());
  insist(normal([...answers]) === normal(names), "cover disagreement");
  console.log(name, masks.length, normal(names));
}

check("six", 6, "05 14 23 25 34 45", "012 013 024 135");
check("seven", 7, "02 12 13 04 15 45 06 36 56", "01 234 035 235 146 246");
check("path", 5, "01 12 23", "024 034 134");
check("triple", 5, "03 04 13 14 23 24", "012 34");
