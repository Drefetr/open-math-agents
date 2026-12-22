"use strict";

const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const {createHash} = require("node:crypto");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const {generateInput} = require("./root_low_two_gen");

const expectedScreen = {
  graphs: 36119419, optimistic: 41, labels: 481, typed: 481, incidence: 47, cover: 29,
};
const expectedModels = "f0a67d7645642082e198c3cc07234d599ad794d34ff3bec34215100e77230845";

function replay() {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "order67-root-low-two-"));
  const modulePath = path.join(directory, "screen.wasm");
  const input = path.join(directory, "projections.bin");
  try {
    execFileSync("rustc", ["+1.98.1", "-O", "--edition=2021", "--target", "wasm32-wasip1",
      path.join(__dirname, "root_low_two.rs"), "-o", modulePath],
    {stdio: "inherit", windowsHide: true});

    const census = generateInput(input);
    console.log(JSON.stringify({generated: census}));
    const stream = fs.openSync(input, "r");
    let rows;
    try {
      rows = execFileSync(process.execPath, ["--no-warnings", __filename, "--screen", modulePath], {
        encoding: "utf8", stdio: [stream, "pipe", "inherit"], windowsHide: true,
      }).trim().split(/\r?\n/).map(JSON.parse);
    } finally {
      fs.closeSync(stream);
    }
    fs.unlinkSync(input);
    const screen = rows.pop();
    assert.deepEqual(screen, expectedScreen);
    assert.equal(rows.length, expectedScreen.cover);
    const models = JSON.stringify(rows);
    assert.equal(createHash("sha256").update(models).digest("hex"), expectedModels);
    console.log(JSON.stringify({screen}));

    const python = process.platform === "win32" ? "python" : "python3";
    const verification = JSON.parse(execFileSync(python, [
      "-IS", path.join(__dirname, "root_low_two_verify.py"),
    ], {input: models, encoding: "utf8", windowsHide: true}));
    assert.deepEqual(verification, {verified: 29, terminal: 3, append: 11, incidence: 15});
    console.log(JSON.stringify({verification}));
  } finally {
    for (const file of fs.readdirSync(directory)) fs.unlinkSync(path.join(directory, file));
    fs.rmdirSync(directory);
  }
}

const args = process.argv.slice(2);
if (args.length === 2 && args[0] === "--screen") {
  const {WASI} = require("node:wasi");
  const wasi = new WASI({version: "preview1", args: [args[1]], stdin: 0});
  const module = new WebAssembly.Module(fs.readFileSync(args[1]));
  wasi.start(new WebAssembly.Instance(module, wasi.getImportObject()));
} else if (args.length === 0) {
  replay();
} else {
  console.error("Usage: node root_low_two.js");
  process.exitCode = 2;
}
