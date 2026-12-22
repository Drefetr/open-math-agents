"use strict";

const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const {createHash} = require("node:crypto");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const {generate} = require("./root_six_spoke_gen");

const expected = new Map([
  ["twelve", {
    input: {
      profiles: 248, cuts: 14518, completions: 3765485,
      sha256: "ae3bc1fbb91db8f32e9121550bc426b87c2e9851b214766a25894d6b4454bc36",
    },
    screen: {graphs: 3765485, optimistic: 0, labels: 0, typed: 0, incidence: 0, cover: 0},
  }],
  ["thirteen", {
    input: {
      profiles: 80, cuts: 490, completions: 4192,
      sha256: "06e42e6eb22aebf07836389bfb20aaeadd39335963403e255d1a1e9219a9cb82",
    },
    screen: {graphs: 4192, optimistic: 8, labels: 30, typed: 30, incidence: 28, cover: 9},
  }],
]);
const expectedModels = "c7fcbfc29bb208f4d8316cbb54fa7ad5a38fa60ea39314a67b57f651c0ae3b02";

function replay(scopes) {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "order67-root-six-spoke-"));
  const modulePath = path.join(directory, "screen.wasm");
  const inputPath = path.join(directory, "projections.bin");
  try {
    execFileSync("rustc", ["+1.98.1", "-O", "--edition=2021", "--target", "wasm32-wasip1",
      path.join(__dirname, "root_six_spoke.rs"), "-o", modulePath],
    {stdio: "inherit", windowsHide: true});

    for (const scope of scopes) {
      const reference = expected.get(scope);
      const output = fs.openSync(inputPath, "w");
      let generated;
      try {
        generated = generate(scope, output);
      } finally {
        fs.closeSync(output);
      }
      assert.deepEqual(generated, reference.input, `${scope} projection census`);
      assert.equal(fs.statSync(inputPath).size, 46 * generated.completions);
      console.log(JSON.stringify({scope, generated}));

      const stream = fs.openSync(inputPath, "r");
      let records;
      try {
        records = execFileSync(process.execPath, ["--no-warnings", __filename, "--screen", modulePath], {
          encoding: "utf8", stdio: [stream, "pipe", "inherit"], windowsHide: true,
        }).trim().split(/\r?\n/).map(line => JSON.parse(line));
      } finally {
        fs.closeSync(stream);
      }
      fs.unlinkSync(inputPath);
      const screen = records.pop();
      assert.deepEqual(screen, reference.screen, `${scope} screen census`);
      assert.equal(records.length, screen.cover);
      console.log(JSON.stringify({scope, screen}));

      if (scope === "thirteen") {
        const models = JSON.stringify(records);
        assert.equal(createHash("sha256").update(models).digest("hex"), expectedModels);
        const python = process.platform === "win32" ? "python" : "python3";
        const verification = JSON.parse(execFileSync(python, [
          "-IS", path.join(__dirname, "root_six_spoke_verify.py"),
        ], {input: models, encoding: "utf8", windowsHide: true}));
        assert.deepEqual(verification, {verified: 9, terminal: 9});
        console.log(JSON.stringify({scope, verification}));
      }
    }
  } finally {
    for (const file of fs.readdirSync(directory)) fs.unlinkSync(path.join(directory, file));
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
  console.error("Usage: node root_six_spoke.js [all|twelve|thirteen]");
  process.exitCode = 2;
} else {
  replay(scope === "all" ? [...expected.keys()] : [scope]);
}
