"use strict";

const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const {generate} = require("./root_no_x_gen");

const expected = new Map([
  ["eleven-no-a", {
    profiles: 3, cuts: 37, completions: 57365,
    sha256: "f92f8bc0d08ae9e6b818769474b0b30d929e51b29530241fdadafd7ae088107f",
  }],
  ["eleven-with-a-forced", {
    profiles: 152, cuts: 37063, allowedCuts: 9506, completions: 419,
    sha256: "a695ee58ec0e26aca6a09d3dcbe320f226e0f39c75087b8dd11bd9b8b2828844",
  }],
  ["eleven-four-eight-spoke", {
    profiles: 35, cuts: 75, completions: 75,
    sha256: "e1477d80918e4cf41532d3789ff2b4d00e735ae8e3f31243be8f37489d65aaf7",
  }],
  ["append", {
    profiles: 2, cuts: 296, completions: 169954,
    sha256: "bbc7bdab6155b86a310104c93f32414c696516412e41f22e3129d36613ec1382",
  }],
  ["swap-high", {
    profiles: 17, cuts: 542, completions: 219889,
    sha256: "d4d51a9ab83ecd165083097b8bc775a1d900c50ec0268d4eb651861ca3e40da1",
  }],
  ["swap-low-one", {
    profiles: 29, cuts: 13570, completions: 4904535,
    sha256: "39732db572fb64ae976894b8d2841ed95fa0dfd1eae330d7b761d21a3aa3cd88",
  }],
]);

function replay(requested) {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "order67-root-no-x-"));
  const modulePath = path.join(directory, "screen.wasm");
  const input = path.join(directory, "projections.bin");
  const total = {profiles: 0, cuts: 0, completions: 0, optimistic: 0};
  try {
    execFileSync("rustc", ["+1.98.1", "-O", "--edition=2021", "--target", "wasm32-wasip1",
      path.join(__dirname, "root_no_x.rs"), "-o", modulePath],
    {stdio: "inherit", windowsHide: true});

    for (const scope of requested) {
      const output = fs.openSync(input, "w");
      let census;
      try {
        census = generate(scope, output);
      } finally {
        fs.closeSync(output);
      }
      assert.deepEqual(census, expected.get(scope), `${scope} projection census`);
      assert.equal(fs.statSync(input).size, 46 * census.completions);

      const stream = fs.openSync(input, "r");
      let scanned;
      try {
        scanned = JSON.parse(execFileSync(process.execPath, ["--no-warnings", __filename, "--screen", modulePath], {
          encoding: "utf8", stdio: [stream, "pipe", "inherit"], windowsHide: true,
        }));
      } finally {
        fs.closeSync(stream);
      }
      fs.unlinkSync(input);
      assert.deepEqual(scanned, {graphs: census.completions, optimistic: 0}, `${scope} optimistic census`);
      for (const key of ["profiles", "cuts", "completions"]) total[key] += census[key];
      total.optimistic += scanned.optimistic;
      console.log(JSON.stringify({scope, ...census, optimistic: scanned.optimistic}));
    }
    if (requested.length === expected.size) {
      assert.deepEqual(total, {profiles: 238, cuts: 51583, completions: 5352237, optimistic: 0});
    }
    console.log(JSON.stringify({total}));
  } finally {
    for (const name of fs.readdirSync(directory)) fs.unlinkSync(path.join(directory, name));
    fs.rmdirSync(directory);
  }
}

const [scope = "all", ...extra] = process.argv.slice(2);
if (scope === "--screen" && extra.length === 1) {
  const {WASI} = require("node:wasi");
  const wasi = new WASI({version: "preview1", args: extra, stdin: 0});
  const module = new WebAssembly.Module(fs.readFileSync(extra[0]));
  wasi.start(new WebAssembly.Instance(module, wasi.getImportObject()));
} else if (extra.length || scope !== "all" && !expected.has(scope)) {
  console.error(`Usage: node root_no_x.js [all|${[...expected.keys()].join("|")}]`);
  process.exitCode = 2;
} else {
  replay(scope === "all" ? [...expected.keys()] : [scope]);
}
