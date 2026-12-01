'use strict';

const {readFileSync} = require('node:fs');
const {WASI} = require('node:wasi');

const [moduleFile, ...args] = process.argv.slice(2);
if (!moduleFile) throw new Error('Supply the compiled WASI module and a replay mode');

const wasi = new WASI({version: 'preview1', args: [moduleFile, ...args]});
const moduleBytes = readFileSync(moduleFile);
const instance = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes), wasi.getImportObject());
wasi.start(instance);
