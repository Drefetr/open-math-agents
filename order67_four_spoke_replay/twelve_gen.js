"use strict";

const fs = require("node:fs");
const path = require("node:path");

const bit = i => 1 << i;
const pop = Array.from({length: 1 << 14}, (_, m) => m.toString(2).replaceAll("0", "").length);
const positive = x => Math.max(0, x);
const modes = ["0-0-0", "0-0-1", "0-1-0", "0-1-1", "0-1-2", "1-0-1", "1-0-2"];

function indices(mask) {
  const result = [];
  for (let remaining = mask; remaining; remaining &= remaining - 1) {
    result.push(31 - Math.clz32(remaining & -remaining));
  }
  return result;
}

function allowed(h, c, old) {
  const b = h + c;
  return c >= 0 && c <= (old ? 7 : 8) && b >= 6 && b <= 11 && b + c <= 17
    && (b !== 11 || c >= 4 && (!old || c !== 6));
}

function generate(mode, outputDir) {
  const [j, l, k] = mode.split("-").map(Number);
  const kept = 7 - j, t = kept + k, r = 4 - l;
  const old = Array.from({length: kept}, (_, i) => i + 1);
  const added = Array.from({length: k}, (_, i) => kept + 1 + i);
  const out = Array.from({length: 13 - t}, (_, i) => t + 1 + i);
  const allOld = [...old, ...out.slice(0, j)];
  const allW = [...added, ...out.slice(j)];
  const allWMask = allW.reduce((m, v) => m | bit(v), 0);
  const oldMask = allOld.reduce((m, v) => m | bit(v), 0);
  const selectedMask = bit(t + 1) - 2;
  const deficitCap = 4 + t - r;
  const fixed = Array(14).fill(-1);
  const adj = Array(14).fill(0);
  fixed[0] = 4;
  adj[0] = oldMask;
  const high = Array(14).fill(0);
  const rowType = Array(14).fill(-1);
  const stats = {profiles: 0, cuts: 0, viableCuts: 0, completions: 0};
  const fd = outputDir ? fs.openSync(path.join(outputDir, `twelve-${mode}.bin`), "w") : null;
  const buffer = Buffer.allocUnsafe(46 * 8192);
  let bytes = 0;

  function write() {
    if (fd === null) return;
    for (let v = 0; v < 14; v++) {
      buffer.writeUInt16LE(adj[v], bytes + 2 * v);
      buffer[bytes + 28 + v] = fixed[v] + 1;
    }
    buffer.writeUInt16LE(selectedMask, bytes + 42);
    buffer[bytes + 44] = r;
    buffer[bytes + 45] = j;
    bytes += 46;
    if (bytes === buffer.length) { fs.writeSync(fd, buffer); bytes = 0; }
  }

  function finish() {
    stats.cuts++;
    const oldT = old.filter(v => fixed[v] === 7 && high[v] === 3);
    const maybeIndependent = !oldT.length || allOld.reduce((s, v) => s + pop[adj[v] & allWMask], 0) <= 10;
    const supportPairs = oldT.map(v => {
      const masks = [];
      for (let a = 0; a < allW.length; a++) for (let b = a + 1; b < allW.length; b++) {
        const omitted = bit(allW[a]) | bit(allW[b]);
        const chosen = allWMask ^ omitted;
        if ((adj[v] & omitted) || !allOld.every(w => w === v || pop[adj[w] & chosen] === 1)) continue;
        masks.push([allW[a], allW[b], chosen]);
      }
      return masks;
    });
    const maybeNonempty = supportPairs.every(list => list.length > 0);
    if (!maybeIndependent && !maybeNonempty) return;
    stats.viableCuts++;
    const optional = [];
    for (const a of out) for (const b of out) {
      if (a < b && !(adj[a] & adj[b])) optional.push([a, b]);
    }

    function complete(index) {
      if (index === optional.length) {
        if (out.some(v => !Array.from({length: 9}, (_, c) => c).some(c => allowed(pop[adj[v]], c, allOld.includes(v))))) return;
        const nonempty = allW.some(v => adj[v] & allWMask);
        if (nonempty ? !maybeNonempty : !maybeIndependent) return;
        if (nonempty && !supportPairs.every(pairs => pairs.some(([a, b, chosen]) =>
          pop[adj[a] & chosen] === 2 && pop[adj[b] & chosen] === 2
            && indices(chosen).every(v => !(adj[v] & chosen))))) return;
        stats.completions++;
        write();
        return;
      }
      complete(index + 1);
      const [a, b] = optional[index];
      if (adj[a] & adj[b]) return;
      if (!maybeNonempty && (bit(a) & allWMask) && (bit(b) & allWMask)) return;
      adj[a] |= bit(b);
      adj[b] |= bit(a);
      complete(index + 1);
      adj[a] ^= bit(b);
      adj[b] ^= bit(a);
    }
    complete(0);
  }

  function cut(delta, gradeSum) {
    const minRaw = 84 + kept + r - 2;
    const excessCap = 5 * (12 - t) + gradeSum - minRaw;
    if (excessCap < 0) return;
    const rows = [...old, ...added];
    const remainingShape = rows.map(v => high[v] - Number(v <= kept));
    const suffix = Array(t + 1).fill(0);
    for (let i = t - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + remainingShape[i];
    if (2 * out.length - suffix[0] > deficitCap - delta) return;
    const counts = Array(out.length).fill(0);
    const columns = Array(out.length).fill(0);
    for (const v of out) adj[v] = allOld.includes(v) ? 1 : 0;
    const prior = [];
    stats.profiles++;

    function place(i) {
      const shortage = counts.reduce((s, h) => s + positive(2 - h), 0);
      const excess = counts.reduce((s, h) => s + positive(h - 2), 0);
      if (shortage > deficitCap - delta + suffix[i] || excess > excessCap) return;
      if (i === t) { finish(); return; }
      const v = rows[i], atOld = v <= kept;
      const same = i > 0 && i !== kept && rowType[v] === rowType[rows[i - 1]];
      for (let m = same ? prior[i - 1] : 0; m < bit(out.length); m++) {
        if (pop[m] !== remainingShape[i] || atOld && j && (m & 1)) continue;
        if (j && !atOld && high[v] === 1 && fixed[v] === 8 && !(m & 1)) continue;
        if (indices(m).some(a => indices((bit(a) - 1) & ~m).some(b => b >= j && columns[a] === columns[b]))) continue;
        prior[i] = m;
        adj[v] = (atOld ? 1 : 0) | (m << (t + 1));
        for (const a of indices(m)) { counts[a]++; columns[a] |= bit(v); adj[out[a]] |= bit(v); }
        place(i + 1);
        for (const a of indices(m)) { counts[a]--; columns[a] ^= bit(v); adj[out[a]] ^= bit(v); }
      }
    }
    place(0);
  }

  const types = [];
  for (let c = 0; c <= 8; c++) for (let h = 0; h <= 7; h++) if (allowed(h, c, false)) {
    types.push({c, h});
  }
  function profile(v, delta, gradeSum) {
    if (v === t + 1) { cut(delta, gradeSum); return; }
    const atOld = v <= kept;
    const requiredDeficit = Math.max(0, kept - v);
    const begin = v === 1 || v === kept + 1 ? 0 : rowType[v - 1];
    for (let index = begin; index < types.length; index++) {
      const {h, c} = types[index];
      if (!allowed(h, c, atOld) || h < Number(atOld) || h - Number(atOld) > out.length - (atOld ? j : 0)) continue;
      if (delta + 8 - c + requiredDeficit > deficitCap) continue;
      fixed[v] = c;
      high[v] = h;
      rowType[v] = index;
      profile(v + 1, delta + 8 - c, gradeSum + h + c);
    }
  }
  profile(1, 0, 0);
  if (fd !== null) { if (bytes) fs.writeSync(fd, buffer, 0, bytes); fs.closeSync(fd); }
  console.log(JSON.stringify({mode, stats}));
}

const requested = process.argv.slice(2);
let outputDir;
if (requested[0] === "--output-dir") {
  if (!requested[1]) throw new Error("Missing path after --output-dir");
  [, outputDir] = requested.splice(0, 2);
  fs.mkdirSync(outputDir, {recursive: true});
}
for (const mode of requested.length ? requested : modes) {
  if (!modes.includes(mode)) throw new Error(`Unknown mode ${mode}`);
  generate(mode, outputDir);
}
