"use strict";

const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const {generate} = require("./old_v_eleven_gen");

const scopes = new Map([
  ["0-2", {
    first: 0, last: 2, profiles: 3, cuts: 92, graphs: 843092,
    sha256: "ba2c4929031158bdd24b96ab47ec3b04364bbfc883b0e6920421b17b23207cc1",
  }],
  ["3-29", {
    first: 3, last: 29, profiles: 27, cuts: 1711, graphs: 3149520,
    sha256: "17e4641c33edabafa92be50f234e17a70da6e8ae0f340038509ebea206cde424",
  }],
  ["30-59", {
    first: 30, last: 59, profiles: 30, cuts: 2363, graphs: 2193232,
    sha256: "6bc5c97cb5b3ab1edf98ce8ee6483294717b545e101cfcb924af8830f73c21a7",
  }],
  ["60-89", {
    first: 60, last: 89, profiles: 30, cuts: 3196, graphs: 3733262,
    sha256: "fe01ed3435afa1a4063706b98633e89949b284450ba9612c0fcc73a126c6933d",
  }],
]);

function replay(requested) {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "order67-old-v-eleven-"));
  const modulePath = path.join(directory, "screen.wasm");
  const input = path.join(directory, "projections.bin");
  const total = {profiles: 0, cuts: 0, graphs: 0, optimistic: 0};
  try {
    execFileSync("rustc", ["+1.98.1", "-O", "--edition=2021", "--target", "wasm32-wasip1",
      path.join(__dirname, "old_v_eleven.rs"), "-o", modulePath],
    {stdio: "inherit", windowsHide: true});
    for (const scope of requested) {
      const {first, last, ...expected} = scopes.get(scope);
      const output = fs.openSync(input, "w");
      let census;
      try {
        census = generate(first, last, output);
      } finally {
        fs.closeSync(output);
      }
      assert.deepEqual(census, expected, `${scope} projection census`);
      assert.equal(fs.statSync(input).size, census.graphs * 32);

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
      assert.deepEqual(scanned, {graphs: census.graphs, optimistic: 0}, `${scope} optimistic census`);
      console.log(JSON.stringify({scope, ...census, optimistic: scanned.optimistic}));
      for (const key of ["profiles", "cuts", "graphs"]) total[key] += census[key];
      total.optimistic += scanned.optimistic;
    }
    if (requested.length === scopes.size) {
      assert.deepEqual(total, {profiles: 90, cuts: 7362, graphs: 9919106, optimistic: 0});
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
} else if (extra.length || scope !== "all" && !scopes.has(scope)) {
  console.error("Usage: node old_v_eleven.js [all|0-2|3-29|30-59|60-89]");
  process.exitCode = 2;
} else {
  replay(scope === "all" ? [...scopes.keys()] : [scope]);
}
