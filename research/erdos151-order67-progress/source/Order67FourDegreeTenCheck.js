// Exact-four checks for two disjoint degree-ten edges and for a four-vertex path.
const independenceElevenWithoutSevenSpokes = process.argv.includes("--independence-eleven");
const independenceEleven = independenceElevenWithoutSevenSpokes ||
  process.argv.includes("--independence-eleven-seven-spoke");
const N=13, all=(1<<13)-1, H=[...Array(N).keys()];
const counts=Array.from({length:all+1},(_,m)=>m.toString(2).replaceAll("0","").length);
const nodes=Array.from({length:all+1},(_,m)=>H.filter(v=>m&(1<<v)));
const flag=(v)=>1<<v;

function screenMatching(hubSpokes) {
  const A=new Int32Array(N), b=new Int32Array(N), c=new Int32Array(N),
    L=new Int32Array(N), dOrd=new Int32Array(N);
  const hubs=[0,1,2,3], others=H.slice(4);
  const mate=[1,0,3,2];
  for(const h of hubs){c[h]=hubSpokes[h];b[h]=10;}
  const validMasks=Array.from({length:16},(_,m)=>m)
    .filter(m=>hubs.every(h=>!(m&flag(h))||!(m&flag(mate[h]))));
  const targets=hubSpokes.map(cv=>9-cv);
  const support=[];
  const stage={shapes:0,bareGraphs:0,optimistic:0,degreeChoices:0,ordinary:0,survivors:0};
  let sample=null;
  function add(a,b){A[a]|=flag(b);A[b]|=flag(a);}
  function remove(a,b){A[a]&=~flag(b);A[b]&=~flag(a);}
  function excess(mask,center){
    let E=0;
    for(const v of nodes[all&~mask&~flag(center)])E+=Math.max(0,counts[A[v]&mask]-2);
    return E;
  }
  function bareSum(mask){return nodes[mask].reduce((u,v)=>u+b[v],0);}
  function openFor(center,old,retained){
    let mask=all&~old&~flag(center);
    for(const u of nodes[retained])mask&=~A[u];
    return mask;
  }
  function mayAddPair(center,target){
    const old=A[center], open=openFor(center,old,old);
    for(const a of nodes[open])for(const v of nodes[open])if(a<v&&!(A[a]&flag(v))){
      const mask=old|flag(a)|flag(v);
      if(bareSum(mask)-excess(mask,center)>=target)return true;
    }
    return false;
  }
  function pure(v){return b[v]===10||(b[v]===9&&c[v]===6);}
  function mayBeImpureWithBareLows(v){
    const candidates=nodes[all&~A[v]&~flag(v)]
      .filter(u=>!pure(u)&&!(A[u]&A[v]));
    return candidates.some(u=>candidates.some(w=>u<w&&!(A[u]&flag(w))&&!(A[u]&A[w])));
  }
  function canHaveTenSuccessor(center){
    const old=A[center];
    for(const dropped of [-1,...nodes[old]]){
      const kept=dropped<0?old:old^flag(dropped), open=openFor(center,old,kept);
      function pays(mask){
        const t=counts[mask];
        return t>=5&&t<=10&&bareSum(mask)-excess(mask,center)>=19+5*t;
      }
      if(pays(kept))return true;
      for(const u of nodes[open]){
        const first=kept|flag(u);
        if(pays(first))return true;
        for(const v of nodes[open])if(u<v&&!(A[u]&flag(v))&&pays(first|flag(v)))return true;
      }
    }
    return false;
  }
  function capAtHub(hub){
    return 5*c[hub]+bareSum(A[hub])-8-excess(A[hub],hub)>=63 &&
      nodes[A[hub]].reduce((d,v)=>d+6-c[v],0)<=3;
  }
  function ordinaryCap(v){
    const type=c[v]*10+b[v];
    let low=13-counts[A[v]];
    if(pure(v)){
      L[v]=c[v]-1;dOrd[v]=b[v]-1;return;
    }
    if(b[v]===9)low=c[v]+2;
    if(type===57)low=mayAddPair(v,37)?10:7;
    if(type===68)low=mayAddPair(v,38)?8:6;
    if(type===78)low=7;
    if(type===59)low=5;
    if(type===48)low=6;
    if(type===58)low=7;
    if(type===67)low=8;
    if(type===47)low=9;
    if(type===56)low=10;
    let d=b[v]===9?11:(type===68||type===78?10:13);
    if(low===c[v]&&!mayBeImpureWithBareLows(v)){low--;d=b[v]-1;}
    L[v]=low;dOrd[v]=d;
  }

  function evaluate(){
    stage.bareGraphs++;
    function maxB(v){
      const d=counts[A[v]];
      return Math.min(9,d+(!independenceElevenWithoutSevenSpokes&&d<=1?7:6));
    }
    for(const v of others){b[v]=maxB(v);c[v]=b[v]-counts[A[v]];}
    if(!hubs.every(capAtHub))return;
    stage.optimistic++;
    function assignDegrees(i){
      if(!hubs.every(capAtHub))return;
      if(i<others.length){
        const v=others[i], d=counts[A[v]], upper=maxB(v);
        for(let bv=Math.max(6,d);bv<=upper;bv++){
          b[v]=bv;c[v]=bv-d;assignDegrees(i+1);
        }
        b[v]=upper;c[v]=upper-d;
        return;
      }
      stage.degreeChoices++;
      for(const v of H)ordinaryCap(v);
      for(const h of hubs)if(nodes[A[h]].reduce((t,v)=>t+L[v],0)<14*(10-c[h])-52)return;
      stage.ordinary++;
      // With at most three old lows, the generic chain may reach eleven.
      for(const v of others)if(b[v]===9&&(!independenceEleven||c[v]>=4)){
        const old=A[v], E=excess(old,v);
        if(5*c[v]+bareSum(old)-7-E>=52 && nodes[old].reduce((a,u)=>a+dOrd[u],0)>=105+E-13*c[v])continue;
        if(!canHaveTenSuccessor(v))return;
      }
      stage.survivors++;
      if(!sample)sample={A:[...A],b:[...b],c:[...c]};
    }
    assignDegrees(0);
  }
  function chooseSupports(index, start, sizes) {
    if(index<others.length){
      for(const m of validMasks){
        if(m<start)continue;
        const next=sizes.map((s,i)=>s+Number(Boolean(m&flag(i))));
        if(next.some((s,i)=>s>targets[i]||s+others.length-1-index<targets[i]))continue;
        support[index]=m;
        chooseSupports(index+1,m,next);
      }
      return;
    }
    A.fill(0);add(0,1);add(2,3);
    for(const [i,m] of support.entries())for(const h of hubs)if(m&flag(h))add(h,others[i]);
    for(const h of hubs)if(excess(A[h],h)>20-4*c[h])return;
    stage.shapes++;
    const pairs=[];
    for(let i=0;i<others.length;i++)for(let j=i+1;j<others.length;j++)if(!(support[i]&support[j]))
      pairs.push([others[i],others[j]]);
    function chooseEdges(index){
      if(index===pairs.length){evaluate();return;}
      chooseEdges(index+1);
      const [v,w]=pairs[index];
      if(!(A[v]&A[w])){
        add(v,w);chooseEdges(index+1);remove(v,w);
      }
    }
    chooseEdges(0);
  }
  chooseSupports(0,0,[0,0,0,0]);
  return {hubSpokes,...stage,sample};
}
for(const c of [[5,4,5,4],[5,4,5,5],[5,5,5,5]]) {
  const result=screenMatching(c);
  console.log(JSON.stringify(result));
  if(result.survivors!==0)throw new Error("Matching candidate survives");
}

function screenPathSupports() {
  const hubs=[0,1,2,3], P=[2,5,10,4], lower=H.slice(4);
  const validMasks=Array.from({length:16},(_,m)=>m)
    .filter(m=>hubs.every(h=>!(m&flag(h))||!(P[h]&m)));
  const survivors=[];
  let tuples=0;
  for(let n=0;n<81;n++){
    const c=hubs.map(h=>3+Math.floor(n/3**h)%3);
    if(c[1]===3||c[2]===3||c[0]+c[1]<8||c[2]+c[3]<8)continue;
    if(c.join("")>c.slice().reverse().join(""))continue;
    tuples++;
    const targets=hubs.map(h=>10-c[h]-counts[P[h]]);
    const masks=[];
    function choose(index,first,sums){
      if(index<lower.length){
        for(const m of validMasks){
          if(m<first)continue;
          const next=sums.map((s,h)=>s+Number(Boolean(m&flag(h))));
          if(next.some((s,h)=>s>targets[h]||s+lower.length-1-index<targets[h]))continue;
          masks[index]=m;
          choose(index+1,m,next);
        }
        return;
      }
      for(const h of hubs){
        let deficit=0, excess=0;
        for(const j of hubs){
          if(P[h]&flag(j)){deficit+=6-c[j];continue;}
          if(j===h)continue;
          const overlap=masks.filter(m=>(m&flag(h))&&(m&flag(j))).length;
          excess+=Math.max(0,counts[P[h]&P[j]]+overlap-2);
        }
        for(const m of masks){
          if(m&flag(h)){
            if(counts[m]===1)deficit--;
          }else{
            excess+=Math.max(0,counts[m&P[h]]-2);
          }
        }
        if(deficit>3||excess>19-4*c[h]+counts[P[h]])return;
      }
      survivors.push({c,masks:masks.slice()});
    }
    choose(0,0,[0,0,0,0]);
  }
  return {tuples,survivors};
}
const path=screenPathSupports();
console.log(JSON.stringify(path));
const expected=[{c:[4,5,5,4],masks:[2,4,5,5,9,9,9,10,10]}];
if(JSON.stringify(path.survivors)!==JSON.stringify(expected))throw new Error("Unexpected path support");
