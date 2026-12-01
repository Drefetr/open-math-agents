const assert = require("node:assert/strict");
const bit = i => 1 << i;
const gradeTenCount = process.argv.includes('--six-grade-ten') ? 6 : 5;
const V = Array.from({length: gradeTenCount}, (_, i) => i);
const X = Array.from({length: 13 - gradeTenCount}, (_, i) => i);
const ALL = (1 << gradeTenCount) - 1;
const sum = values => values.reduce((a,b)=>a+b,0);
const bits = Array.from({length: 256}, (_,mask)=>X.filter(i=>mask&bit(i)));
const size = bits.map(row=>row.length);
const allEdges = V.flatMap((u,i)=>V.slice(i+1).map(v=>[u,v]));
const pairs = (positions,k) => {
  if (!k) return [[]];
  return positions.flatMap((v,i)=>pairs(positions.slice(i+1),k-1).map(rest=>[v,...rest]));
};
function permutations(prefix,rest) {
  if (!rest.length) return [prefix];
  return rest.flatMap(v=>permutations([...prefix,v],rest.filter(u=>u!==v)));
}

function run(d) {
  const D = V.slice(0,d);
  const P = V.slice(d);
  const dMask = bit(d)-1;
  const pMask = ALL^dMask;
  const relabel = permutations([],D).flatMap(left=>permutations([],P).map(right=>[...left,...right]));
  const stats = {d,graphs:0,withModes:0,cuts:0,pass:0};
  const residue = [];
  for (let e = 0; e < bit(allEdges.length); e++) {
    const adj=Array(V.length).fill(0);
    for (const [i,[u,v]] of allEdges.entries()) if (e&bit(i)) {adj[u]|=bit(v);adj[v]|=bit(u);}
    if (allEdges.some(([u,v])=>(adj[u]&bit(v))&&(adj[u]&adj[v]))) continue;
    if (relabel.some(map=>sum(allEdges.map(([u,v],i)=> (adj[map[u]]&bit(map[v])) ? bit(i):0)) < e)) continue;
    stats.graphs++;
    const degree=adj.map(v=>size[v]);
    const independent=mask=>bits[mask].every(v=>!(adj[v]&mask));
    const modes=D.map(u=>{
      const list=[];
      for (let selected=0;selected<=ALL;selected++) {
        if ((selected&bit(u))||(adj[u]&~selected)||!independent(selected)) continue;
        const omit = size[selected]===2 && !(selected&pMask);
        const include = size[selected]===3 && degree[u]>=2 && size[selected&pMask]<=2;
        if (!omit&&!include) continue;
        const outside=bits[ALL^(selected|bit(u))];
        const crossings=outside.map(v=>size[adj[v]&selected]);
        if (crossings.some(k=>k>2)) continue;
        list.push({omit,selected,outside,crossings});
      }
      return list;
    });
    if (modes.some(list=>!list.length)) continue;
    stats.withModes++;

    // Old neighbors of a D have to be eligible in at least one mode of that D.
    const available=[];
    for (let mask=0;mask<=ALL;mask++) {
      if (!independent(mask)) continue;
      if (bits[mask&dMask].every(u=>modes[u].some(mode=>
        !(mask&mode.selected) && size[mask] <= (mode.omit ? 2 : 4-size[mode.selected&pMask]) &&
        !mode.outside.some((v,j)=>mode.crossings[j]===2 && (mask&bit(v)))
      ))) available.push(mask);
    }
    const cut=[];
    const remain=D.map(u=>4-degree[u]);
    const pCount=Array(P.length).fill(0);

    function screen() {
      stats.cuts++;
      const pHeight = P.map((u,i)=>degree[u]+pCount[i]);
      function crosses(mark, mode) {
        const exact = mode.omit;
        const tf = mode.selected;
        const old = X.filter(i=>cut[i]&bit(mark));
        const options = X.filter(i=>(!(cut[i]&bit(mark)))&&(!(cut[i]&tf)));
        const newCount=(exact?4:2)-old.length;
        if (newCount<0) return false;
        const fixedLambda = sum(P.map((u,i)=>(tf&bit(u))?pHeight[i]-4:0));
        if (fixedLambda>2) return false;
        for (const appended of pairs(options,newCount)) {
          const selected=old.concat(appended);
          if (selected.some(i=>cut[i]&tf || exact&&size[cut[i]]>2)) continue;
          const omitF=mode.outside.map((v,j)=>mode.crossings[j]+selected.filter(i=>cut[i]&bit(v)).length);
          if (omitF.some(k=>k>2 || exact&&k!==2)) continue;
          const rest=X.filter(i=>!selected.includes(i));
          const xCross=rest.map(i=>size[cut[i]&tf]);
          if (xCross.some(k=>k>2)) continue;
          const slots=xCross.map(k=>2-k);
          const deficit=sum(omitF.map(k=>2-k))+sum(slots);
          const minInternal=selected.map(i=>Math.max(0,2-size[cut[i]]));
          if (exact) {
            if (sum(minInternal)!==sum(slots)) continue;
          } else if (fixedLambda+sum(selected.map(i=>size[cut[i]]-2))+deficit>2) continue;
          const eligible=selected.map(i=>rest.map((v,j)=>j).filter(j=>!(cut[i]&cut[rest[j]])));
          function fill(j) {
            if (j===selected.length) return true;
            const room=eligible[j].filter(k=>slots[k]);
            for (const use of pairs(room,minInternal[j])) {
              for (const i of use) slots[i]--;
              const good=fill(j+1);
              for (const i of use) slots[i]++;
              if (good) return true;
            }
            return false;
          }
          if (fill(0)) return true;
        }
        return false;
      }
      if (D.every(u=>modes[u].some(mode=>crosses(u,mode)))) {
        stats.pass++;
        residue.push({adj,cut:[...cut],pHeight});
      }
    }

    function enumerate(start) {
      if (cut.length===X.length) { screen(); return; }
      const left=X.length-cut.length-1;
      for (let j=start;j<available.length;j++) {
        const mask=available[j];
        if (D.some(u=>remain[u] < Number(!!(mask&bit(u))) || remain[u]-Number(!!(mask&bit(u))) > left)) continue;
        if (P.some((u,i)=>degree[u]+pCount[i]+Number(!!(mask&bit(u))) > 10 || degree[u]+pCount[i]+Number(!!(mask&bit(u)))+left < 5)) continue;
        for (const u of bits[mask&dMask]) remain[u]--;
        for (const u of bits[mask&pMask]) pCount[u-d]++;
        cut.push(mask);
        enumerate(j);
        cut.pop();
        for (const u of bits[mask&dMask]) remain[u]++;
        for (const u of bits[mask&pMask]) pCount[u-d]--;
      }
    }
    enumerate(0);
  }
  console.log(JSON.stringify(stats));
  if (process.argv.includes('--dump')) for (const row of residue) console.log(JSON.stringify(row));
  const expected = gradeTenCount === 5
    ? [[35, 0, 0, 0], [57, 2, 0, 0], [57, 8, 0, 0], [35, 15, 94, 0], [14, 12, 337, 6]]
    : [[111, 0, 0, 0], [231, 23, 1257, 11], [271, 44, 44, 0],
       [231, 86, 102, 0], [111, 48, 81, 0], [38, 28, 414, 0]];
  assert.deepEqual([stats.graphs, stats.withModes, stats.cuts, stats.pass], expected[d - 1]);
}

const ds = process.argv.slice(2).filter(x=>/^\d+$/.test(x)).map(Number);
for (const d of ds.length ? ds : V.map(i => i + 1)) {
  assert.ok(d >= 1 && d <= V.length);
  run(d);
}
