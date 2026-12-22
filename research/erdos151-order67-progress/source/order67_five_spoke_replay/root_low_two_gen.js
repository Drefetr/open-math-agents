"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const {generate} = require("./root_no_x_gen");

function generateInput(path) {
  const output = fs.openSync(path, "w");
  let census;
  try {
    census = generate("swap-low-two", output);
  } finally {
    fs.closeSync(output);
  }
  assert.deepEqual(census, {
    profiles: 1043, cuts: 1241542, completions: 36119419,
    sha256: "d63411eefc548f9df724c8bc9789e76f8f1104118b14635c26908249c204e9b7",
  });
  assert.equal(fs.statSync(path).size, 46 * census.completions);
  return census;
}

module.exports = {generateInput};
