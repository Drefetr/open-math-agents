"use strict";

const fs = require("node:fs");
const {WASI} = require("node:wasi");

const [modulePath, ...guestArgs] = process.argv.slice(2);
if (!modulePath) throw new Error("Usage: node run_wasi.js MODULE [--input FILE] [GUEST_ARGS...]");

let input;
if (guestArgs[0] === "--input") {
  if (!guestArgs[1]) throw new Error("Missing file after --input");
  input = guestArgs.splice(0, 2)[1];
}

const stdin = input === undefined ? 0 : fs.openSync(input, "r");
try {
  const wasi = new WASI({version: "preview1", args: [modulePath, ...guestArgs], stdin});
  const module = new WebAssembly.Module(fs.readFileSync(modulePath));
  wasi.start(new WebAssembly.Instance(module, wasi.getImportObject()));
} finally {
  if (input !== undefined) fs.closeSync(stdin);
}
