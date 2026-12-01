// Four P on fourteen highs, with two seven-spoke highs.
// Common P center, and two seven-spoke highs missing all other centers, are excluded in the note.
const ALL = (1 << 14) - 1;
const PS = [0,1,2,3];
const ZS = [4,5];
const US = [6,7,8,9,10,11,12,13];
const cases = [
  ['outside-and-isolated', [6,-1]],
  ['same-outside', [6,6]],
  ['distinct-outside', [6,7]],
  ['p-and-isolated', [0,-1]],
  ['p-and-outside', [0,6]],
  ['distinct-p', [0,1]],
];
const indices = [[]];
const counts = new Uint8Array(ALL + 1);
for (let mask = 1; mask <= ALL; mask++) {
  const bit = mask & -mask;
  counts[mask] = counts[mask ^ bit] + 1;
  indices.push([31 - Math.clz32(bit), ...indices[mask ^ bit]]);
}
const bits = mask => indices[mask];
const pop = mask => counts[mask];
const dump = process.argv.includes('--dump');
const chosenCase = process.argv.find(arg => arg.startsWith('--case='));
const cutOnly = process.argv.includes('--cuts-only');

function compare(a, b) {
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
  return 0;
}

function permutations(a) {
  if (a.length < 2) return [a];
  return a.flatMap((i, k) => permutations(a.filter((_, j) => j !== k)).map(tail => [i, ...tail]));
}

function budget(adj, possible, grade, low, mark, support) {
  const selected = bits(support);
  const B = 25 + selected.reduce((sum,i) => sum+grade[i],0);
  let excess = 8;
  let deficit = selected.reduce((sum,i) => sum+7-low[i],0);
  for (const i of bits(ALL ^ (support | 1<<mark))) {
    excess += Math.max(0,pop(adj[i] & support)-2);
    deficit += Math.max(0,2-pop(possible[i] & support));
  }
  return B-excess >= 63 && deficit <= 10;
}

function run(name, parent) {
  const kZ = Array(14).fill(0);
  for (const u of parent) if (u>=0) kZ[u]++;
  const K = PS.reduce((sum,p)=>sum+kZ[p],0);
  const outsideUpper = US.reduce((sum,u)=>sum+(kZ[u]?4:3),0);
  const suffixUpper = US.map((_,i)=>US.slice(i).reduce((sum,u)=>sum+(kZ[u]?4:3),0));
  suffixUpper.push(0);
  const perms = permutations(PS).filter(p=>PS.every(i=>kZ[i]===kZ[p[i]])).map(p=>{
    const remap = Array.from({length:1<<PS.length}, (_,mask)=>bits(mask).reduce((m,i)=>m|1<<p[i],0));
    return {p,remap};
  });
  const stats = {pGraphs:0,crossingCuts:0,starCuts:0,completions:0,passes:0};
  const survivors=[];
  const center = Array(14).fill(0);
  for (let j=0;j<2;j++) if (parent[j]>=0) {
    center[ZS[j]] |= 1<<parent[j];
    center[parent[j]] |= 1<<ZS[j];
  }

  function checkCut(pGraph, columns) {
    stats.crossingCuts++;
    const adj = [...center];
    for (const p of PS) adj[p]|=pGraph[p];
    for (const [j,mask] of columns.entries()) {
      adj[US[j]]|=mask;
      for (const p of bits(mask)) adj[p]|=1<<US[j];
    }
    const possible=[...adj], optional=[];
    for (const i of US) for (const j of US) if (i<j && !(adj[i]&adj[j])) {
      optional.push([i,j]);
      possible[i]|=1<<j;
      possible[j]|=1<<i;
    }
    const grade=possible.map((neighbors,i)=>i<PS.length?10:i<US[0]?7+pop(adj[i]):Math.min(9,6+pop(neighbors)));
    const low=grade.map((v,i)=>i<PS.length?5:i<US[0]?7:Math.min(6,9-pop(adj[i])));
    const stars = graph=>PS.every(p=>budget(adj,graph,grade,low,p,adj[p]));
    if (!stars(possible)) return;
    stats.starCuts++;
    if (cutOnly) return;

    function exactGrade() {
      stats.completions++;
      const high=adj.map(pop);
      for (const i of US) {
        grade[i]=Math.min(9,6+high[i]);
        low[i]=grade[i]-high[i];
      }
      if (!stars(adj)) return;
      stats.passes++;
      if (dump || survivors.length<20) survivors.push({adj:[...adj],grade:[...grade],low:[...low]});
    }
    function complete(pos) {
      if (pos===optional.length) return exactGrade();
      complete(pos+1);
      const [u,v]=optional[pos];
      if (adj[u]&adj[v] || pop(adj[u])>=9 || pop(adj[v])>=9) return;
      adj[u]|=1<<v;
      adj[v]|=1<<u;
      complete(pos+1);
      adj[u]^=1<<v;
      adj[v]^=1<<u;
    }
    complete(0);
  }

  function startCross(pGraph) {
    const degree=pGraph.map(pop);
    if (PS.some(p=>degree[p]<1+kZ[p] || degree[p]>5-kZ[p])) return;
    const lowerBonus=2*ZS.length*PS.length-4*K-PS.reduce((sum,p)=>sum+kZ[p]*degree[p],0);
    if (outsideUpper<lowerBonus) return;
    const stabilizer=[];
    for (const {p,remap} of perms) {
      const image=Array(PS.length);
      for (const u of PS) image[p[u]]=remap[pGraph[u]];
      const order=compare(image,pGraph);
      if (order<0) return;
      if (!order) stabilizer.push(remap);
    }
    stats.pGraphs++;
    const allowed=Array.from({length:1<<PS.length},(_,i)=>i).filter(mask=>bits(mask).every(p=>!(pGraph[p]&mask)));
    const remaining=degree.map((d,p)=>5-d-kZ[p]);
    const assigned=[];
    function cross(start,bonus) {
      const i=assigned.length;
      const left=US.length-i;
      if (remaining.some(n=>n>left) || bonus+suffixUpper[i]<lowerBonus) return;
      if (!left) {
        for (const remap of stabilizer) {
          const image=assigned.map(mask=>remap[mask]);
          for (let a=0,b=0;a<US.length;a=b) {
            b=a+1;
            while (b<US.length && kZ[US[b]]===kZ[US[a]]) b++;
            const block=image.slice(a,b).sort((x,y)=>x-y);
            for (let j=a;j<b;j++) image[j]=block[j-a];
          }
          if (compare(image,assigned)<0) return;
        }
        return checkCut(pGraph,assigned);
      }
      const u=US[i];
      const sameGroup=i>0 && kZ[u]===kZ[US[i-1]];
      const permitted=remaining.reduce((mask,n,p)=>n?mask|1<<p:mask,0);
      const required=remaining.reduce((mask,n,p)=>n===left?mask|1<<p:mask,0);
      for (let j=sameGroup?start:0;j<allowed.length;j++) {
        const mask=allowed[j];
        if ((mask&permitted)!==mask || (mask&required)!==required) continue;
        const high=pop(mask)+kZ[u];
        const cap=Math.min(6,9-high);
        for (const p of bits(mask)) remaining[p]--;
        assigned.push(mask);
        cross(j,bonus+(cap-5+kZ[u])*pop(mask));
        assigned.pop();
        for (const p of bits(mask)) remaining[p]++;
      }
    }
    cross(0,0);
  }

  const adj=Array(PS.length).fill(0);
  const pEdges=PS.flatMap(i=>PS.filter(j=>j>i).map(j=>[i,j]));
  function graphs(i) {
    if (i===pEdges.length) return startCross(adj);
    graphs(i+1);
    const [a,b]=pEdges[i];
    if (adj[a]&adj[b]) return;
    adj[a]|=1<<b;
    adj[b]|=1<<a;
    graphs(i+1);
    adj[a]^=1<<b;
    adj[b]^=1<<a;
  }
  graphs(0);
  console.log(JSON.stringify({name,stats,survivors}));
}

for (const [name,parent] of cases) if (!chosenCase || chosenCase.slice(7)===name) run(name,parent);
