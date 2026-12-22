"use strict";

const {stats, screen, profileSkeletons} = require("./checker");

const profiles = [
  ["XXXXX", [2,2,2,2,2], [8,8,8,8,8], 0, 1],
  ["XXXXV", [2,2,2,2,1], [8,8,8,8,8], 0, 0],
  ["YXXXX", [4,2,2,2,2], [7,8,8,8,8], 1, 2],
  ["YXXXV", [4,2,2,2,1], [7,8,8,8,8], 1, 1],
  ["YXXVV", [4,2,2,1,1], [7,8,8,8,8], 1, 0],
  ["AXXXX", [3,2,2,2,2], [7,8,8,8,8], 1, 1],
  ["AXXXV", [3,2,2,2,1], [7,8,8,8,8], 1, 0],
  ["RXXXX", [2,2,2,2,2], [7,8,8,8,8], 1, 0],
];

function* check() {
  for (const [name, h, c, d, ell] of profiles) {
    const totals = stats();
    const cfg = {chosenW: [7,8,9,10,11], omitted: [12,13], c, markC: 8,
      markF: 5+d, markR: 6, ambient: 18, forbidPY: true};
    for (const graph of profileSkeletons({h, c, ell}, 1, 1-d, totals)) screen(graph, cfg, totals);
    yield [name, totals];
  }
}

module.exports = {check};
