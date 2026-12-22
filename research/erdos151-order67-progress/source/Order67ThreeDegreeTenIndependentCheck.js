// Exact-three bare high skeleton check when the three degree-ten hubs are independent.

const N=13, all=(1<<13)-1, H=[...Array(13).keys()];
const counts=Array.from({length:all+1},(_,m)=>m.toString(2).replaceAll("0","").length);
const nodes=Array.from({length:all+1},(_,m)=>H.filter(v=>m&(1<<v)));
const flag=(v)=>1<<v;
function screenIndependent(cFirst) {
  const A=new Int32Array(N), b=new Int32Array(N), c=new Int32Array(N), L=new Int32Array(N);
  const hubs=[0,1,2], variable=H.slice(3);
  for(const h of hubs){b[h]=10;c[h]=h===0?cFirst:4;}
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
  function capAtHub(hub){
    return 5*c[hub]+bareSum(A[hub])-8-excess(A[hub],hub)>=63 &&
      nodes[A[hub]].reduce((d,v)=>d+6-c[v],0)<=3;
  }
  function ordinaryCap(v){
    const type=c[v]*10+b[v];
    let low=13-counts[A[v]];
    if(pure(v)){
      L[v]=c[v]-1;return;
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
    if(low===c[v]&&!mayBeImpureWithBareLows(v))low--;
    L[v]=low;
  }

  function evaluate(){
    stage.bareGraphs++;
    function maxB(v){const d=counts[A[v]];return Math.min(9,d+(d<=1?7:6));}
    for(const v of variable){b[v]=maxB(v);c[v]=b[v]-counts[A[v]];}
    if(!hubs.every(capAtHub))return;
    stage.optimistic++;
    function types(i){
      if(!hubs.every(capAtHub))return;
      if(i<variable.length){
        const v=variable[i], d=counts[A[v]], max=maxB(v);
        for(let bv=Math.max(6,d);bv<=max;bv++){b[v]=bv;c[v]=bv-d;types(i+1);}
        b[v]=max;c[v]=max-d;
        return;
      }
      stage.degreeChoices++;
      for(const v of H)ordinaryCap(v);
      for(const h of hubs)if(nodes[A[h]].reduce((t,v)=>t+L[v],0)<14*(10-c[h])-52)return;
      stage.ordinary++;
      for(const v of variable){
        if(b[v]!==9||c[v]!==6)continue;
        const hubNeighbors=A[v]&7;
        if(counts[hubNeighbors]!==2)continue;
        const [third]=nodes[A[v]&~7];
        if(b[third]!==8&&!(b[third]===9&&c[third]===6))continue;
        let candidates=all&~A[v]&~flag(v);
        for(const h of nodes[hubNeighbors])candidates&=~A[h];
        if(counts[candidates]<2)return;
      }
      stage.survivors++;
      if(!sample)sample={adjacency:[...A],bare:[...b],spokes:[...c]};
    }
    types(0);
  }
  const support=[];
  const targets=hubs.map(h=>10-c[h]);
  function supportChoices(index,start,sizes){
    if(index<10){
      for(let m=start;m<8;m++){
        const next=sizes.map((s,i)=>s+Number(Boolean(m&flag(i))));
        if(next.some((s,i)=>s>targets[i]||s+9-index<targets[i]))continue;
        support[index]=m;
        supportChoices(index+1,m,next);
      }
      return;
    }
    const overlap=(i,j)=>support.filter(s=>(s&flag(i))&&(s&flag(j))).length;
    const a=overlap(0,1), b=overlap(0,2), d=overlap(1,2);
    if(a+b>4*targets[0]-17||a+d>7||b+d>7)return;
    stage.shapes++;
    A.fill(0);
    for(const [i,s] of support.entries())for(const h of hubs)if(s&flag(h))add(h,i+3);
    const pairs=[];
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(!(support[i]&support[j]))pairs.push([i+3,j+3]);
    function choose(i){
      if(i===pairs.length){evaluate();return;}
      choose(i+1);
      const [v,w]=pairs[i];
      if(!(A[v]&A[w])){add(v,w);choose(i+1);remove(v,w);}
    }
    choose(0);
  }
  supportChoices(0,0,[0,0,0]);
  return {cFirst,...stage,sample};
}
for(const c of [3,4])console.log(JSON.stringify(screenIndependent(c)));
