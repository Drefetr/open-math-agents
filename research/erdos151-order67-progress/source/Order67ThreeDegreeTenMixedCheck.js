// Exact-three high skeleton check for the (5,4) edge and one isolated hub.

const independenceElevenWithoutSevenSpokes = process.argv.includes("--independence-eleven");
const independenceEleven = independenceElevenWithoutSevenSpokes ||
  process.argv.includes("--independence-eleven-seven-spoke");
const N=13, all=(1<<13)-1, p=0, q=1, r=2, x=3;
const P=[4,5,6,7], Q=[8,9,10,11,12], H=[...Array(13).keys()];
const Pmask=P.reduce((m,v)=>m|(1<<v),0), Qmask=Q.reduce((m,v)=>m|(1<<v),0);
const counts=Array.from({length:all+1},(_,m)=>m.toString(2).replaceAll("0","").length);
const nodes=Array.from({length:all+1},(_,m)=>H.filter(v=>m&(1<<v)));
const submask=(m)=>Array.from({length:m+1},(_,s)=>s).filter(s=>(s&m)===s);
const flag=(v)=>1<<v;

function screenMixedEdge(cR) {
  const A=new Int32Array(N), b=new Int32Array(N), c=new Int32Array(N), L=new Int32Array(N), dOrd=new Int32Array(N);
  b[p]=b[q]=b[r]=10; c[p]=5;c[q]=4;c[r]=cR;
  for(const v of P)b[v]=9;
  const highs=[p,q,r], variable=[x,...Q];
  const stage={bareGraphs:0, optimistic:0, degreeChoices:0, ordinary:0, survivors:0};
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
    for(const v of P){
      c[v]=9-counts[A[v]];
      if(c[v]>6)return;
    }
    stage.bareGraphs++;
    function maxB(v){
      const d=counts[A[v]];
      return Math.min(9,d+(!independenceElevenWithoutSevenSpokes&&d<=1?7:6));
    }
    for(const v of variable){b[v]=maxB(v);c[v]=b[v]-counts[A[v]];}
    if(!capAtHub(q)||!capAtHub(r))return;
    stage.optimistic++;
    function types(i){
      if(!capAtHub(q)||!capAtHub(r))return;
      if(i<variable.length){
        const v=variable[i], d=counts[A[v]], max=maxB(v);
        for(let bv=Math.max(6,d);bv<=max;bv++){b[v]=bv;c[v]=bv-d;types(i+1);}
        b[v]=max;c[v]=max-d;
        return;
      }
      stage.degreeChoices++;
      for(const v of H)ordinaryCap(v);
      for(const h of highs)if(nodes[A[h]].reduce((t,v)=>t+L[v],0)<14*(10-c[h])-52)return;
      stage.ordinary++;
      // With at most three old lows, the generic chain may reach eleven.
      for(const v of H)if(b[v]===9&&(!independenceEleven||c[v]>=4)){
        const old=A[v], E=excess(old,v);
        if(5*c[v]+bareSum(old)-7-E>=52 && nodes[old].reduce((a,u)=>a+dOrd[u],0)>=105+E-13*c[v])continue;
        if(!canHaveTenSuccessor(v))return;
      }
      stage.survivors++;
      if(!sample)sample={adjacency:[...A],bare:[...b],spokes:[...c]};
    }
    types(0);
  }
  for(const rp of submask(Pmask).filter(m=>counts[m]>=1&&counts[m]<=2)){
    for(let rx=0;rx<=1;rx++){
      const j=10-cR-counts[rp]-rx;
      if(j<0||j>5)continue;
      for(const rq of submask(Qmask).filter(m=>counts[m]===j)){
        for(const xp of submask(rx?(Pmask^rp):Pmask).filter(m=>counts[m]<=2)){
          const minimum=8-counts[rp]-counts[xp];
          if(minimum>5)continue;
          for(const xq of submask(rx?(Qmask^rq):Qmask)){
            A.fill(0);
            add(p,q);
            for(const v of P)add(p,v);
            for(const v of Q)add(q,v);
            if(rx)add(r,x);
            for(const v of nodes[rp|rq])add(r,v);
            for(const v of nodes[xp|xq])add(x,v);
            function crossing(i,total){
              if(i===Q.length){if(total>=minimum)evaluate();return;}
              if(total+Q.length-i<minimum)return;
              crossing(i+1,total);
              const v=Q[i];
              for(const u of P){
                if(A[u]&A[v])continue;
                add(u,v);crossing(i+1,total+1);remove(u,v);
              }
            }
            crossing(0,0);
          }
        }
      }
    }
  }
  return {cR,...stage,sample};
}
for(const cR of [3,4]){
  const result=screenMixedEdge(cR);
  console.log(JSON.stringify(result));
  if(independenceEleven&&result.survivors!==0)throw new Error("Mixed-edge candidate survives");
}
