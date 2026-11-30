"use strict";

const assert = require("node:assert/strict");

// Each type stores an upper bound for ordinary low degree minus purity,
// and a lower bound for ordinary degree deficit plus purity.
function highTypes(maxEightSpokes) {
  const types = [];
  for (let c = 0; c <= maxEightSpokes; c++) {
    types.push({ b: 8, c, adjustedLow: c - 1, adjustedDeficit: 6 });
  }
  const sevenLow = [5, 6, 7, 8, 6, 7, 6];
  const sixLow = [7, 8, 9, 8, 9, 10, 6];
  for (let c = 0; c <= 6; c++) {
    types.push({
      b: 7, c, adjustedLow: sevenLow[c], adjustedDeficit: c === 6 ? 4 : 1,
    });
  }
  for (let c = 0; c <= 6; c++) {
    types.push({
      b: 6, c, adjustedLow: sixLow[c], adjustedDeficit: c === 6 ? 2 : 0,
    });
  }
  return types;
}

function enumerate(maxEightSpokes) {
  const types = highTypes(maxEightSpokes);
  const result = [];

  for (let t = 4; t <= 9; t++) {
    for (let lowSpokes = 0; lowSpokes <= Math.min(7, 9 - t); lowSpokes++) {
      if (t + lowSpokes < 7) continue;
      const minBare = 12 + 5 * t;
      const minOrdinaryLow = 15 * t + lowSpokes - 47;
      const minLowBare = 7 * t + lowSpokes - 21;

      function extend(first, chosen, bare, lowBare, ordinaryLow, deficit) {
        const left = t - chosen.length;
        if (deficit > 14 || bare + 8 * left < minBare) return;
        if (lowBare + 6 * left < minLowBare) return;
        if (ordinaryLow + 10 * left < minOrdinaryLow) return;
        if (left === 0) {
          result.push({
            t, lowSpokes, bare, lowBare,
            slack: ordinaryLow - minOrdinaryLow,
            types: chosen.map(({ b, c }) => b * 10 + c),
          });
          return;
        }
        for (let i = first; i < types.length; i++) {
          const type = types[i];
          chosen.push(type);
          extend(
            i, chosen, bare + type.b, lowBare + type.c,
            ordinaryLow + type.adjustedLow, deficit + type.adjustedDeficit,
          );
          chosen.pop();
        }
      }

      extend(0, [], 0, 0, 0, 0);
    }
  }
  return result;
}

const initial = enumerate(5);
assert.equal(initial.length, 25);
for (const row of initial) {
  assert.ok(row.t === 6 || row.t === 7);
  assert.ok(row.lowSpokes <= 2);
  assert.ok(row.types.every(type => type < 80 || type === 84 || type === 85));
}

const afterExcludingLargeEightSpokes = enumerate(3);
assert.equal(afterExcludingLargeEightSpokes.length, 14);
for (const row of afterExcludingLargeEightSpokes) {
  assert.ok(row.types.every(type => type < 80));
  assert.equal(row.bare, 12 + 5 * row.t);
  assert.ok(row.slack <= 2);
  // Only (7,6) can be pure in a candidate, losing one unit from the
  // adjusted ordinary low bound. Its only positive-slack row has slack one.
  if (row.types.includes(76)) {
    assert.ok(row.slack <= 1);
    if (row.slack > 0) assert.equal(row.types.filter(type => type === 76).length, 1);
  }
}

const survivors = afterExcludingLargeEightSpokes.filter(row => row.slack >= 2);
assert.deepEqual(survivors, [{
  t: 6, lowSpokes: 1, bare: 42, lowBare: 22, slack: 2,
  types: [73, 73, 73, 73, 75, 75],
}]);

console.log(JSON.stringify({
  initialRows: initial.length,
  secondPassRows: afterExcludingLargeEightSpokes.length,
  survivors,
}, null, 2));
