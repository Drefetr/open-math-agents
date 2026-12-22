const m = process.argv.includes('--m8') ? 8 : 9, n = 14;
const U = Array.from({length: n-m}, (_,i) => m+i);
const P = [...Array(m).keys()];
const ALL = (1 << n) - 1, PM = (1 << m) - 1;
const bits = [[]], count = new Uint8Array(ALL + 1);
for (let mask = 1; mask <= ALL; mask++) {
  const bit = mask & -mask;
  bits[mask] = [31 - Math.clz32(bit), ...bits[mask ^ bit]];
  count[mask] = count[mask ^ bit] + 1;
}
const bit = i => 1 << i;
const sum = a => a.reduce((x, y) => x+y,0);
const pairs = U.flatMap(a => U.filter(b => b > a).map(b => [a,b]));
const perms = [];
function permute(prefix, unused) {
  if (!unused.length) { perms.push(prefix); return; }
  for (const u of unused) permute([...prefix, u], unused.filter(v=>v!==u));
}
permute([],U);
const square = a => sum(a.map(v => v*v));
const stats = {uGraphs: 0, profiles: 0, degreeSequences: 0, pGraphs: 0, pOrbits: 0, pWithMasks: 0, fullCuts: 0, stars: 0};
const sequences = new Map();

for (let mask = 0; mask < 1 << pairs.length; mask++) {
  const adj = Array(n).fill(0);
  for (const [j,[a,b]] of pairs.entries()) if (mask&bit(j)) { adj[a]|=bit(b); adj[b]|=bit(a); }
  if (pairs.some(([a,b]) => (adj[a]&bit(b)) && (adj[a]&adj[b]))) continue;
  const tag = p => pairs.reduce((v,[a,b],i)=>v|((adj[p[a-m]]&bit(p[b-m]))?bit(i):0),0);
  const images = perms.map(tag);
  if (images.some(v=>v<mask)) continue;
  const autos = perms.filter((p,i)=>images[i]===mask);
  stats.uGraphs++;
  const lambda = adj.map(a=>count[a]);
  const k = Array(n).fill(0);
  function profiles(i){
    if(i<n){for(k[i]=0;k[i]<=9-lambda[i];k[i]++) profiles(i+1); return;}
    const I = sum(k);
    if((I&1)!==(m&1)||I>4*m) return;
    const c = U.map(u=>Math.min(6,9-k[u]-lambda[u]));
    const D=sum(U.map((u,j)=>k[u]*(c[j]-5))), L=sum(U.map(u=>k[u]*lambda[u]));
    if(D<0) return;
    const cap=D+7*I+L-2*m*U.length;
    const base=Math.floor(I/m), extra=I%m;
    if(cap < (m-extra)*base*base+extra*(base+1)*(base+1)) return;
    const key = U.reduce((s,u)=>s*10+k[u],0);
    if (autos.some(p=>p.reduce((s,u)=>s*10+k[u],0)<key)) return;
    const entry={adj, k:[...k], c, D, I, L, cap};
    stats.profiles++;
    function assign(e, rem, low, used) {
      if(e.length===m){
        const id=e.join('');
        if(!sequences.has(id)) sequences.set(id,[]);
        sequences.get(id).push(entry);
        return;
      }
      const left=m-e.length-1;
      for(let x=low; x<=4 && x*(left+1)<=rem && used+x*x<=cap; x++) if(rem-x<=4*left) {
        assign([...e,x],rem-x,x,used+x*x);
      }
    }
    assign([],I,0,0);
  }
  profiles(m);
}

const survivors=[];
for (const [seq,profiles] of sequences) {
  stats.degreeSequences++;
  const e=[...seq].map(Number), required=e.map(x=>5-x);
  const adj=Array(n).fill(0);
  const before={...stats};
  const seen=new Set();
  const relabelings=[];
  function relabel(p,pool){
    if(p.length===m){relabelings.push(p);return;}
    for(const i of pool) if(e[i]===e[p.length]) relabel([...p,i],pool.filter(j=>i!==j));
  }
  relabel([],P);
  const addOrbits=()=>{
    const mapped=Array(m).fill(0);
    for(const p of relabelings){
      for(const j of P) mapped[p[j]]=bits[adj[j]].reduce((mask,v)=>mask|bit(p[v]),0);
      seen.add(mapped.join(','));
    }
  };
  function inspect(){
    stats.pGraphs++;
    if(process.argv.includes('--p-only')) return;
    const key=adj.slice(0,m).join(',');
    if(seen.has(key)) return;
    addOrbits();
    stats.pOrbits++;
    for(const p of P){
      const omitted=PM^(adj[p]|bit(p));
      const excess=sum(bits[omitted].map(w=>Math.max(0,count[adj[p]&adj[w]]-2)));
      if(excess>4-e[p]) return;
    }
    const bySize=Array.from({length:m+1},()=>[]);
    for(let mask=0;mask<=PM;mask++) if(bits[mask].every(p=>!(adj[p]&mask)&&e[p])) {
      const excess=sum(bits[PM^mask].map(p=>Math.max(0,count[adj[p]&mask]-2)));
      bySize[count[mask]].push({mask,excess});
    }
    if(!profiles.some(a=>U.every(u=>bySize[a.k[u]].length))) return;
    stats.pWithMasks++;
    for(const profile of profiles){
      if(!U.every(u=>bySize[profile.k[u]].length)) continue;
      const {k,c,cap}=profile;
      const remaining=[...e], K=Array(n).fill(0);
      const vertices=[...U].sort((a,b)=>bySize[k[a]].length-bySize[k[b]].length);
      function cut(i, allowance) {
        if(i===vertices.length){
          stats.fullCuts++;
          // Use the complete graded high upper bounds at the P marks.
          const b=U.map((u,j)=>c[j]+count[profile.adj[u]]+k[u]);
          const G=[...adj];
          for(const u of U){
            G[u]=profile.adj[u]|K[u];
            for(const p of bits[K[u]]) G[p]|=bit(u);
          }
          for(const p of P){
            const support=G[p], outside=bits[ALL^(support|bit(p))];
            const chosen=bits[support&~PM];
            const shortage=sum(outside.map(w=>Math.max(0,2-count[G[w]&support])));
            const excess=sum(outside.map(w=>Math.max(0,count[G[w]&support]-2)));
            if(shortage>sum(chosen.map(u=>c[u-m]-5))) return;
            if(excess>4-sum(chosen.map(u=>10-b[u-m]))) return;
          }
          stats.stars++;
          survivors.push({adj:G,c,b});
          return;
        }
        const u=vertices[i], left=vertices.length-i-1;
        const available=P.reduce((mask,p)=>mask|(remaining[p]?bit(p):0),0);
        const mandatory=P.reduce((mask,p)=>mask|(remaining[p]>left?bit(p):0),0);
        const bad=bits[profile.adj[u]].reduce((mask,v)=>mask|K[v],0);
        for(const {mask,excess} of bySize[k[u]]){
          if((mask&~available)||(mandatory&~mask)||(bad&mask)||excess>allowance) continue;
          K[u]=mask;
          for(const p of bits[mask]) remaining[p]--;
          cut(i+1,allowance-excess);
          for(const p of bits[mask]) remaining[p]++;
        }
        K[u]=0;
      }
      cut(0,cap-square(e));
    }
  }
  const need=[...required];
  function generate(i){
    if (i===m){inspect();return;}
    if (need[i]<0) return;
    let pool=0, forced=0;
    for(let j=i+1;j<m;j++){
      if(need[j]&&!(adj[i]&adj[j])) pool|=bit(j);
    }
    if(count[pool]<need[i]) return;
    for(let j=i+1;j<m;j++){
      let future=0;
      for(let l=i+1;l<m;l++) if(j!==l&&need[l]&&!(adj[j]&adj[l])) future++;
      if(need[j]>future) forced|=bit(j);
    }
    if(forced&~pool || count[forced]>need[i]) return;
    function choices(mask,pool,left){
      if(!left){
        adj[i]|=mask;
        for(const j of bits[mask]) {adj[j]|=bit(i);need[j]--;}
        generate(i+1);
        for(const j of bits[mask]) {adj[j]^=bit(i);need[j]++;}
        adj[i]^=mask;
        return;
      }
      if(count[pool]<left) return;
      const first=pool&-pool;
      choices(mask|first,pool^first,left-1);
      choices(mask,pool^first,left);
    }
    choices(forced,pool^forced,need[i]-count[forced]);
  }
  generate(0);
  if(process.argv.includes('--detail')) console.log(JSON.stringify({seq,profiles:profiles.length,pGraphs:stats.pGraphs-before.pGraphs,pOrbits:stats.pOrbits-before.pOrbits,cuts:stats.fullCuts-before.fullCuts,stars:stats.stars-before.stars}));
}
console.log(JSON.stringify(stats));
if(process.argv.includes('--dump')) for(const row of survivors) console.log(JSON.stringify(row));

if (stats.stars) process.exitCode = 1;
