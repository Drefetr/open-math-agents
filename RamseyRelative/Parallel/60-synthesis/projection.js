"use strict";
// A fresh enumeration of the two unweighted circulants. Keep the r neighbours
// as low bits in one word, and all other labels in a second word.
function assert(b, why) { if (!b) throw Error(why) }
function pop(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return ((x + (x >>> 4) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}
function projection(n,steps,h) {
  const range = n => Array.from({length:n},(_,i)=>i);
  const adj = (x,y) => steps.includes(Math.abs(x-y)) || steps.includes(n-Math.abs(x-y));
  const S = range(n).filter(i=>adj(0,i)), r=S.length;
  const v = S.concat(range(n).filter(i=>!S.includes(i)));
  const bit = i=>1<<(i<r?i:i-r);
  const NB = v.map(i=>range(n).filter(j=>adj(i,v[j])));
  const L=NB.map(t=>t.reduce((a,i)=>i<r?a|bit(i):a,0));
  const H=NB.map(t=>t.reduce((a,i)=>i>=r?a|bit(i):a,0));
  assert(r<=8 && n-r<=30 && v[r]===0,"layout");
  for(let i=0;i<n;i++){
    assert(!adj(v[i],v[i]) && NB[i].length===r,"simple regular");
    for(let j=0;j<i;j++){
      let common=(L[i]&L[j])|(H[i]&H[j]);
      assert(Boolean(common)!==adj(v[i],v[j]),"triangle or distance");
    }
  }
  let A=[],B=[],P=range(r).map(()=>[]);
  function ind(i,l,u){
    let k=pop(l)+pop(u);
    assert(k<=r,"oversize independent set");
    if(k===r){
      if(u&1) B.push(u);
      else {
        A.push([l,u]);
        if(pop(l)===1) P[31-Math.clz32(l)].push(u);
      }
    }
    for(let j=i;j<n;j++) if(!((L[j]&l)|(H[j]&u)))
      ind(j+1,j<r?l|bit(j):l,j<r?u:u|bit(j));
  }
  ind(0,0,0);
  assert(B.length && A.length,"empty support family");
  // Reject masks cheaply using a prefix of pairwise diverse supports.
  let seed=7829;
  for(let i=A.length-1;i;i--){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    let j=seed%(i+1);[A[i],A[j]]=[A[j],A[i]];
  }
  let AL=Int32Array.from(A,t=>t[0]), AH=Int32Array.from(A,t=>t[1]);
  let X=[],cost=range(h+1).fill(0), masks=0;
  function sets(i,l,u,e) {
    masks++;
    let k=0;
    while(k<AL.length && (AL[k]&l | AH[k]&u)) k++;
    if(k===AL.length){
      assert(pop(u)<=e,"outside test");
      X.push({l,u,e});cost[e]++;
    }
    for(let j=i;j<n;j++) {
      let f=e+pop(L[j]&l)+pop(H[j]&u);
      if(f<=h)sets(j+1,j<r?l|bit(j):l,j<r?u:u|bit(j),f);
    }
  }
  sets(0,0,0,0);
  // Edges shared by two induced subgraphs are exactly the edges of
  // the intersection. S itself has no edges.
  function edges(l,u){
    let tot=0;
    while(u){
      let j=r+31-Math.clz32(u);
      u^=bit(j);
      tot+=pop(L[j]&l)+pop(H[j]&u);
    }
    return tot;
  }
  let pairs=0;
  for(let i=0;i<X.length;i++)for(let j=0;j<=i;j++){
    let a=X[i],b=X[j];
    if(a.e+b.e-edges(a.l&b.l,a.u&b.u)<=h){
      pairs++;
      assert(B.some(t=>!(t&(a.u|b.u))),"missed support");
    }
  }
  let damage=0,exceptional=0,refined=0;
  function damageSets(i,l,u,d){
    damage++;
    let lost=pop(l);
    for(let k=0;k<r;k++) if(!(l&bit(k))){
      let t=P[k],j=0;
      while(j<t.length && (t[j]&u))j++;
      if(j===t.length)lost++;
    }
    // If lost <= d, the outside test alone pays it.
    if(lost>d){
      exceptional++;
      for(let k=0;k<X.length;k++){
        let a=X[k];
        if(a.u&~u)continue;
        refined++;
        let c=a.e+d-pop(a.u),rest=u&~a.u;
        while(rest){
          let j=r+31-Math.clz32(rest);
          c+=pop(L[j]&~l);
          rest^=bit(j);
        }
        assert(c>=lost,"damage test");
      }
    }
    if(d<h)for(let j=i;j<n;j++)
      damageSets(j+1,j<r?l|bit(j):l,j<r?u:u|bit(j),d+1);
  }
  damageSets(0,0,0,0);
  return {n,r,h,supports:[A.length,B.length,P.flat().length],masks,cost,pairs,damage,exceptional,refined};
}
for (let args of [[13,[1,5],3],[35,[8,12,14,17],4],[35,[8,12,14,17],7]]) {
  console.log(JSON.stringify(projection(...args)));
}
