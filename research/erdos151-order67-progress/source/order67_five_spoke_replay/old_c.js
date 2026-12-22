"use strict";

const {stats, screen, profileSkeletons} = require("./checker");

// These retained-W profiles use the envelope seventeen after X and Y are absent.
const profiles = [
  ["CVVVVV", [5,1,1,1,1,1], [6,8,8,8,8,8], 2, 0],
  ["AAVVVV", [3,3,1,1,1,1], [7,7,8,8,8,8], 2, 0],
  ["CAVVVV", [5,3,1,1,1,1], [6,7,8,8,8,8], 3, 1],
  ["AAAVVV", [3,3,3,1,1,1], [7,7,7,8,8,8], 3, 1],
  ["PVVVVV", [6,1,1,1,1,1], [5,8,8,8,8,8], 3, 0],
  ["DAVVVV", [4,3,1,1,1,1], [6,7,8,8,8,8], 3, 0],
  ["CRVVVV", [5,2,1,1,1,1], [6,7,8,8,8,8], 3, 0],
  ["CAJVVV", [5,3,0,1,1,1], [6,7,8,8,8,8], 3, 0],
  ["AARVVV", [3,3,2,1,1,1], [7,7,7,8,8,8], 3, 0],
  ["AAAJVV", [3,3,3,0,1,1], [7,7,7,8,8,8], 3, 0],
];

function* check() {
  for (const [name, h, c, d, ell] of profiles) {
    const totals = stats();
    const cfg = {chosenW: [7,8,9,10,11,12], omitted: [13], c, markC: 6,
      markF: 2+d, markR: 5, ambient: 17, forbidPY: false};
    for (const graph of profileSkeletons({h, c, ell}, 4, 3-d, totals)) screen(graph, cfg, totals);
    yield [name, totals];
  }
}

module.exports = {check};
