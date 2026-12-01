'use strict';

const fs = require('node:fs');
const [inputPath, outputPath] = process.argv.slice(2);
const input = fs.readFileSync(inputPath);
const encoding = input[0] === 255 && input[1] === 254 ? 'utf16le' : 'utf8';
const data = input.toString(encoding).trim();
const projections = data.split(/\r?\n/).flatMap(line => {
  const match = line.match(/^projection adj (\[.*?\]) c (\[.*?\]) h (\[.*?\])/);
  return match ? [match.slice(1).map(JSON.parse)] : [];
});
const check = require('node:assert/strict');
const expected = data.match(/pretyped: (\d+)/);
check.ok(expected, 'Expected a complete projected high-graph replay');
check.equal(projections.length, Number(expected[1]));
const all = (1 << 14) - 1;
const pop = new Uint8Array(all + 1);
for (let m = 1; m <= all; m++) pop[m] = pop[m >>> 1] + (m & 1);
const bit = v => 1 << v;
const floor = [0,0,0,0,0,0,0,0,0,52,63,74];
function vertices(mask) {
  const list = [];
  for (let m = mask; m; m &= m-1) list.push(31 - Math.clz32(m & -m));
  return list;
}
const stats = {projections: projections.length, labeled: 0};
const output = [];

for (const [adj, upper, h] of projections) {
  const c = [...upper];
  const fixed = h[0] + 1;
  const domains = c.map((cap,v) => v < fixed ? [cap] :
    Array.from({length: cap + 1}, (_,d) => cap - d)
      .filter(x => h[v] + x >= 6 && h[v] + x <= 11 && (h[v] + x !== 11 || x === 4)));
  const pure = (b, low) => b === 11 || b === 10 && low === 6 || b === 9 && low === 7;
  const cost = (b, low) => pure(b, low) ? 14 - b : b === 10 ? 1 : 0;
  const supportInfo = [];
  function collect(available, selected) {
    if (!available) {
      const chosen = vertices(selected);
      const omitted = vertices(all ^ selected);
      const t = chosen.length;
      if (t > 11) return;
      const crossing = adj.map(m => pop[m & selected]);
      const excess = omitted.reduce((sum,v) => sum + Math.max(0,crossing[v]-2),0);
      const shortage = omitted.reduce((sum,v) => sum + Math.max(0,2-crossing[v]),0);
      const totalH = chosen.reduce((sum,v) => sum + h[v],0);
      supportInfo.push({selected,chosen,t,crossing,excess,shortage,totalH});
      return;
    }
    const here = available & -available;
    const v = 31 - Math.clz32(here);
    collect(available ^ here, selected);
    collect((available ^ here) & ~adj[v], selected | here);
  }
  collect(all,0);

  function options(mark, cm) {
    const b = h[mark] + cm;
    if (b === 6) return null;
    const list = [];
    for (const info of supportInfo) {
      const {selected,chosen,t,crossing,excess,shortage,totalH} = info;
      if (selected & bit(mark)) continue;
      const k = crossing[mark];
      const lost = h[mark] - k;
      const otherExcess = excess - Math.max(0,k-2);
      const otherShort = shortage - Math.max(0,2-k);
      const maxLow = chosen.reduce((sum,v) => sum + upper[v],0);
      for (let n = Math.max(9,b + lost,t); n <= 11; n++) {
        const steps = n - b;
        if (t > h[mark] + 2*steps - lost) continue;
        const r = Math.max(0, cm - steps + lost);
        if (t + r > n) continue;
        const centered = Math.max(0,k+r-2);
        const charge = otherExcess + centered;
        const free = 5*n + 28 + t - r - floor[n] - 8*t;
        const rawDemand = floor[n] + charge - 5*(n-t) - totalH;
        const need = Math.max(rawDemand, otherShort-free);
        if (need > maxLow) continue;
        const room = 17*n-134-charge;
        if (room < 0) continue;
        list.push({chosen,need,room});
      }
    }
    return list;
  }

  const probes = domains.map((domain,v) => new Map(domain.map(low => [low,options(v, low)])));
  const order = Array.from({length:14-fixed},(_,i) => i+fixed)
    .sort((a,b) => domains[a].length - domains[b].length);
  const assigned = Array.from({length:14},(_,i) => i < fixed);
  const exactCost = c.map((low,v) => assigned[v] ? cost(low+h[v],low) : 0);
  function hasTerminal(v) {
    const choices = probes[v].get(c[v]);
    return choices === null || choices.some(({chosen,need,room}) => {
      let low = 0, used = 0;
      for (const x of chosen) {
        low += c[x];
        used += exactCost[x];
      }
      return low >= need && used <= room;
    });
  }

  function screen(depth, eleven) {
    for (let v = 0; v < 14; v++) {
      if (assigned[v] && !hasTerminal(v)) return;
    }
    if (depth !== order.length) {
      const v = order[depth];
      assigned[v] = true;
      for (const low of domains[v]) {
        const b = h[v] + low;
        if (b === 11 && ((eleven & adj[v]) || pop[eleven] === 2)) continue;
        c[v] = low;
        exactCost[v] = cost(b,low);
        screen(depth+1, b === 11 ? eleven | bit(v) : eleven);
      }
      assigned[v] = false;
      c[v] = upper[v];
      exactCost[v] = 0;
      return;
    }
    stats.labeled++;
    output.push({adj,h,c:[...c]});
  }
  screen(0,1);
}
console.log(JSON.stringify(stats));
check.equal(stats.labeled, 84);
fs.writeFileSync(outputPath, JSON.stringify(output));
