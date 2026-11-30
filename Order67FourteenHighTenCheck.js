"use strict";

const assert = require("node:assert/strict");

// A row is (bare degree, low bare degree, upper adjusted ordinary low
// degree, lower adjusted ordinary deficit). Adjustments include purity.
function types(stage) {
  const rows = [];
  const add = (b, c, ordinaryLow, deficit) => {
    rows.push({ b, c, ordinaryLow, deficit });
  };

  if (stage === "initial") {
    for (const row of [
      [8, 0, 5, 0], [8, 1, 6, 0], [8, 2, 4, 0],
      [8, 3, 3, 0], [8, 3, 4, 2], [8, 3, 5, 3],
      [8, 4, 6, 3], [8, 5, 5, 3], [8, 6, 5, 6],
    ]) add(...row);
  } else {
    for (let c = 0; c <= 5; c++) {
      const pure = stage === "pureEight" || c === 5;
      const ordinaryLow = {
        noSixEight: [5, 6, 4, 5, 4, 4],
        smallExtras: [2, 3, 4, 5, 4, 4],
        pureEight: [-1, 0, 1, 2, 3, 4],
      }[stage][c];
      const deficit = pure ? 6 : stage !== "noSixEight" || c === 4 ? 3 : 0;
      add(8, c, ordinaryLow, deficit);
    }
  }

  const smallExtras = stage === "smallExtras" || stage === "pureEight";
  for (let c = 0; c <= 6; c++) {
    if (c === 5) {
      add(7, c, 5, smallExtras ? 1 : 0);
      add(7, c, 6, 3);
      add(7, c, 7, 4);
    } else if (c === 6) {
      add(7, c, 6, 4);
    } else {
      const ordinaryLow = c >= 4 ? c + 2 : c + (smallExtras ? 5 : 6);
      add(7, c, ordinaryLow, smallExtras ? 1 : 0);
    }
  }
  [7, 8, 9, 8, 9, 10, 6].forEach((ordinaryLow, c) =>
    add(6, c, ordinaryLow, c === 6 ? 2 : 0)
  );
  return rows;
}

function enumerate(order, retained, stage) {
  const options = types(stage);
  const floor = order === 9 ? 52 : 63;
  const degreeBudget = order === 9 ? 19 : 36;
  const result = [];
  const minimumHighs = Math.ceil((floor + retained - 2 - 5 * order) / 3);

  for (let t = minimumHighs; t <= order; t++) {
    for (let low = 0; low <= Math.min(retained, order - t, 6); low++) {
      if (t + low < retained) continue;
      const minBare = 5 * t + floor + retained - 2 - 5 * order;
      const minLowBare = 7 * t + low + floor - 5 * order - 28;
      const minOrdinaryLow = 15 * t + low + 2 * (67 - order) - 15 * order - 28;
      const maxDeficit = degreeBudget - (retained - 2);

      function extend(first, chosen, bare, lowBare, ordinaryLow, deficit) {
        const left = t - chosen.length;
        if (deficit > maxDeficit || bare + 8 * left < minBare) return;
        if (lowBare + 6 * left < minLowBare) return;
        if (ordinaryLow + 10 * left < minOrdinaryLow) return;
        if (left === 0) {
          result.push({
            t, low, bare, lowBare,
            slack: ordinaryLow - minOrdinaryLow,
            types: chosen.map(({ b, c }) => 10 * b + c),
          });
          return;
        }
        for (let i = first; i < options.length; i++) {
          const row = options[i];
          chosen.push(row);
          extend(
            i, chosen, bare + row.b, lowBare + row.c,
            ordinaryLow + row.ordinaryLow, deficit + row.deficit,
          );
          chosen.pop();
        }
      }
      extend(0, [], 0, 0, 0, 0);
    }
  }
  return result;
}

const first = enumerate(10, 8, "initial");
assert.equal(first.length, 10);
assert.ok(first.every(row => row.t === 7 && row.bare === 54));
assert.equal(first.filter(row => row.low === 1).length, 9);
assert.deepEqual(first.filter(row => row.low !== 1), [{
  t: 7, low: 2, bare: 54, lowBare: 36, slack: 0,
  types: [86, 86, 86, 86, 86, 73, 73],
}]);

assert.deepEqual(enumerate(10, 7, "noSixEight"), []);
assert.deepEqual(enumerate(10, 8, "noSixEight"), []);
assert.deepEqual(enumerate(9, 8, "smallExtras"), []);

const last = enumerate(9, 7, "pureEight");
assert.equal(last.length, 25);
assert.equal(last.filter(row => row.t === 6 && row.low === 1).length, 20);
assert.equal(last.filter(row => row.t === 6 && row.low === 2).length, 2);
assert.equal(last.filter(row => row.t === 7 && row.low === 0).length, 3);
assert.ok(last.every(row => row.slack <= 2));
assert.ok(last.filter(row => row.slack > 0).every(row => row.t === 6 && row.low === 1));
const swaps = last.filter(row => row.slack >= 2);
assert.deepEqual(swaps, [
  { t: 6, low: 1, bare: 42, lowBare: 22, slack: 2, types: [85, 73, 73, 73, 73, 65] },
  { t: 6, low: 1, bare: 42, lowBare: 22, slack: 2, types: [73, 73, 73, 73, 75, 75] },
]);

console.log(JSON.stringify({
  initialMarkedTenRows: first.length,
  markedTenRowsAfterPurity: [0, 0],
  localNineWithEightSpokes: 0,
  localNineWithSevenSpokes: last.length,
  swaps,
}, null, 2));
