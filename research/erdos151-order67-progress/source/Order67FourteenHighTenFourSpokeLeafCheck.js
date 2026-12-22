// Necessary extra-link and private-count checks at a sole seven-spoke leaf.
// The input must be a complete dump of the g=1 star survivors, not a sampled list.
const fs=require('node:fs');
const data=fs.readFileSync(process.argv[2]);
const text=data.toString(data[0]===255?'utf16le':'utf8').trim();
const {counter,examples}=JSON.parse(text.slice(text.indexOf('{')));
if(counter.survivors!==examples.length) throw Error('Run --dump.');
const all=(1<<14)-1;
const masks=[[]], pop=new Uint8Array(1<<14);
for(let m=1;m<=all;m++){const bit=m&-m;masks.push([31-Math.clz32(bit),...masks[m^bit]]);pop[m]=pop[m^bit]+1;}
const bits=m=>masks[m];
const stats={input:examples.length,applicable:0,excluded:0,unchecked:0,remains:0};
const residues=[];
const skipped=[];
const includeW=process.argv.includes('--allow-w');
const allowManyTen=process.argv.includes('--allow-many-ten');
for(const {adj,upper,profile,rows} of examples) {
  const v=7, [s]=bits(adj[v]);
  const skip = reason => {
    stats.unchecked++;
    skipped.push({adj,upper,profile,rows,reason});
  };
  if(!allowManyTen&&upper.some((b,i)=>i!==0&&b===10)){skip('another possible ten');continue;}
  if(s===undefined){skip('isolated seven-spoke');continue;}
  if(s>=7&&!includeW){skip('uncovered mate');continue;}
  const h=adj.map(popMask=>pop[popMask]);
  const potentialSupports=[];
  if (upper[s]>=8 || upper.filter(b=>b===10).length>=3) {
    for(let mask=0;mask<=all;mask++){
      if(!(mask&1<<s) || mask&1<<v || pop[mask]!==4 || bits(mask).some(i=>adj[i]&mask)) continue;
      const chosen=bits(mask);
      let B=30+chosen.reduce((sum,i)=>sum+upper[i],0), E=4;
      let deficit=chosen.reduce((sum,i)=>sum+7+h[i]-upper[i],0);
      for(const i of bits(all ^ (mask|1<<v))){
        const cross=pop[adj[i]&mask]; E+=Math.max(0,cross-2);deficit+=Math.max(0,2-cross);
      }
      const slack=Math.min(B-E-63,10-deficit);
      if(slack>=0) potentialSupports.push({mask,slack});
    }
  }
  stats.applicable++;
  let b, c;
  const pure=[0,...profile.flatMap(([b,c],j)=> b===10||b===9&&c===6 ? [j+1] : [])];
  const good=[0,v,...profile.flatMap(([b,c],j)=> b===10||b===9&&c>=5||b===8&&c===6 ? [j+1] : [])];
  const independent=(mask,a=adj)=>bits(mask).every(i=>!(a[i]&mask));
  const highCandidates=bits(all ^ (adj[s] | 1<<s)).filter(i =>
    !pure.includes(i) && !(adj[i]&adj[s]));
  const candidateMask=highCandidates.reduce((m,i)=>m|1<<i,0);
  const highSubsets=[];
  for(let mask=candidateMask;;mask=(mask-1)&candidateMask){
    if(independent(mask)) highSubsets.push(mask);
    if(mask===0) break;
  }
  const canExtendCache=new Map();
  function canExtend(number, selectedHigh) {
    const key=(b*4+number)*(1<<14)+selectedHigh;
    if(canExtendCache.has(key)) return canExtendCache.get(key);
    const start=b+number;
    if(start>10) return false;
    const grade=[...upper];
    for(const i of bits(selectedHigh)) {
      grade[i]=Math.min(grade[i],9);
      if(grade[i]===9&&h[i]===3) grade[i]=8;
    }
    const old=adj[s];
    const seen=new Set();
    function fits(n,support,r,centerOrd) {
      const chosen=bits(support);
      const floor=n===9?52:63;
      let raw=5*(n-chosen.length)+chosen.reduce((sum,i)=>sum+grade[i],0);
      let defect=chosen.reduce((sum,i)=>sum+7+h[i]-grade[i],0);
      let excess=Math.max(0,r+pop[old&support]-2);
      if(raw-excess<floor) return false;
      let ordinary=centerOrd+chosen.reduce((sum,i)=>sum+(pure.includes(i)?grade[i]===10?4:5:
        i>=1&&i<=6&&grade[i]===9 ? 2 : 0),0);
      const maxOrd=n===9?19:36;
      if(ordinary>maxOrd) return false;
      for(const i of bits(all ^ (support|1<<s))) {
        const crossing=pop[adj[i]&support];
        ordinary+=Math.max(0,crossing-2);excess+=Math.max(0,crossing-2);defect+=Math.max(0,2-crossing);
      }
      return raw-excess>=floor && 5*n+28-r-defect>=floor && ordinary<=maxOrd;
    }
    function visit(n, support, r) {
      const state=(n*8+r)*(1<<14)+support;
      if(seen.has(state)) return false;
      seen.add(state);
      if(n>=9 && fits(n,support,r,Math.max(0,2*start-n-2))) return true;
      if(n===10) return false;
      const candidates=bits(all ^ (support|1<<s));
      function advance(kept,lows,maxNew){
        if(visit(n+1,kept,lows)) return true;
        let previous=[];
        for(const i of candidates){
          if(adj[i]&kept) continue;
          const next=kept|1<<i;
          if(visit(n+1,next,lows)) return true;
          if(maxNew===2&&previous.some(j=>!(adj[i]&1<<j)&&visit(n+1,next|1<<j,lows))) return true;
          previous.push(i);
        }
        return false;
      }
      if(advance(support,r,1)) return true;
      if(pop[support]<n && advance(support,Math.max(0,r-1),2)) return true;
      return bits(support).some(i=>advance(support^1<<i,r,2));
    }
    const result=visit(start,old|selectedHigh,c);
    canExtendCache.set(key,result);
    return result;
  }
  function linkCanPass(highMask,e) {
    const highs=bits(highMask), hs=highs.length;
    const ordinaryDegree=b+e;
    const noLowHolder=new Set([s,v,...bits(adj[s]),...highs]);
    const compatible=potentialSupports.filter(({mask,slack})=>!(mask&highMask) && slack>=upper[s]-b);
    // If domination of J or the low-slot private-triple restriction cannot be
    // forced, retain this case for a different argument.
    if(compatible.some(({slack})=>slack>=upper[s]-b+1)) return true;
    const qualified=new Set(compatible.flatMap(({mask})=>bits(mask&~(1<<s))));
    const bad=bits(all).filter(i=>!qualified.has(i)&&!good.includes(i)&&!noLowHolder.has(i));
    const light=bits(all).filter(i=>qualified.has(i)&&!noLowHolder.has(i));
    const lowSlots=14+light.length+Math.floor(3*bad.length/5);
    const baseHighSlot=Math.max(2,hs>=2?3:0,Math.min(5,hs));
    if(lowSlots+baseHighSlot<33-ordinaryDegree) return false;
    if (process.argv.includes('--pentagon') && 2*(33-ordinaryDegree-baseHighSlot-14-light.length)>bad.length) {
      // A gain over one half per remaining bad holder requires an all-high C5.
      function canCycle(cycle) {
        const eligible=cycle.reduce((mask,i)=>mask|1<<i,0);
        if(!independent(eligible)) return false;
        if(cycle.some(i=>i>=1&&i<=6&&upper[i]>=9)) return false;
        function finishCycle(previous,available) {
          if(!available.length) return !(adj[previous]&adj[cycle[0]]);
          return available.some((i,index)=> !(adj[previous]&adj[i]) &&
            finishCycle(i,[...available.slice(0,index),...available.slice(index+1)]));
        }
        return finishCycle(cycle[0],cycle.slice(1));
      }
      function chooseCycle(start,cycle) {
        if(cycle.length===5) return canCycle(cycle);
        return bad.slice(start).some((i,off)=>chooseCycle(start+off+1,[...cycle,i]));
      }
      if(!chooseCycle(0,[])) return false;
    }
    if(e===1) return false;
    for(let k=0;k<e;k++) if(!canExtend(1,k<hs?1<<highs[k]:0)) return false;
    const neighbors=Array(e).fill(0);
    const pairs=[];
    let pairMask=Array.from({length:e},()=>Array(e).fill(0));
    for(let i=0;i<e;i++)for(let j=i+1;j<e;j++){
      if(i<hs&&j<hs&&adj[highs[i]]&adj[highs[j]]) continue;
      pairMask[i][j]=1<<pairs.length;
      pairs.push([i,j]);
    }
    const required=[];
    const chooseGroup=(k,start,sel)=>{
      if(k===0){
        const high=sel.filter(i=>i<hs).reduce((m,i)=>m|1<<highs[i],0);
        if(!canExtend(sel.length,high)){
          let possibilities=0;
          for(let i=0;i<sel.length;i++)for(let j=i+1;j<sel.length;j++) possibilities|=pairMask[sel[i]][sel[j]];
          required.push(possibilities);
        }
        return;
      }
      for(let i=start;i<=e-k;i++) chooseGroup(k-1,i+1,[...sel,i]);
    };
    for(let k=2;k<=Math.min(e,3);k++) chooseGroup(k,0,[]);
    if(required.includes(0)) return false;
    for(let i=0;i<e;i++){
      let incidence=0;
      for(let j=0;j<e;j++) if(i!==j) incidence|=pairMask[Math.min(i,j)][Math.max(i,j)];
      if(!incidence) return false;
      required.push(incidence);
    }
    const qHighNeeded=33-ordinaryDegree-lowSlots;
    function highSlotPass() {
      if(qHighNeeded<=2) return true;
      if(qHighNeeded===3 && pop[adj[s]&~(1<<v)]>0 && highs.some((_,i)=>neighbors[i]&((1<<hs)-1))) return true;
      for(let mask=0;mask<1<<e;mask++) {
        const group=bits(mask);
        if(group.length<qHighNeeded||group.length>5) continue;
        if(group.length>=4&&group.some(i=>i>=hs)) continue;
        if(group.some(i=>i>=hs&&(neighbors[i]&mask)!==(mask^1<<i))) continue;
        let triple=false;
        for(const i of group) for(const j of group) if(i<j&&!(neighbors[i]&1<<j))
          for(const k of group) if(j<k&& !((neighbors[i]|neighbors[j])&1<<k)) triple=true;
        if(!triple) return true;
      }
      return false;
    }
    const allEdges=(1<<pairs.length)-1;
    function search(index,picked) {
      const still=allEdges ^ ((1<<index)-1);
      if(required.some(vertices=>!(vertices&(picked|still)))) return false;
      if(index===pairs.length) return highSlotPass();
      const [i,j]=pairs[index];
      if(!(neighbors[i]&neighbors[j])){
        neighbors[i]|=1<<j;neighbors[j]|=1<<i;
        if(search(index+1,picked|1<<index)) return true;
        neighbors[i]^=1<<j;neighbors[j]^=1<<i;
      }
      return search(index+1,picked);
    }
    return search(0,0);
  }
  let firstPass;
  const maxGrade=upper[s];
  const minGrade=s<=6?upper[s]:Math.max(6,h[s]);
  for(b=maxGrade;b>=minGrade&&!firstPass;b--){
    c=b-h[s];
    const maxExtra=b===10?0:b===9?(c===6?0:2):13-b;
    for(let e=maxExtra;e>=0&&!firstPass;e--)for(const highMask of highSubsets){
      if(pop[highMask]>e) continue;
      if(b===9&&c>=5&&pop[highMask]!==e) continue;
      if(linkCanPass(highMask,e)){firstPass={b,e,highs:bits(highMask)};break;}
    }
  }
  if(firstPass){stats.remains++;residues.push({adj,upper,profile,rows,firstPass});}
  else stats.excluded++;
}
console.log(JSON.stringify({stats,residues,skipped}));
