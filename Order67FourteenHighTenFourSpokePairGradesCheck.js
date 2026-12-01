const fs = require('node:fs');
const data = fs.readFileSync(process.argv[2]);
const input = data.toString(data[0] === 255 ? 'utf16le' : 'utf8').trim();
const indexes = [[]], count = new Uint8Array(1 << 14);
for (let m = 1; m < count.length; m++) {
  const bit = m & -m;
  indexes.push([31 - Math.clz32(bit), ...indexes[m ^ bit]]);
  count[m] = count[m ^ bit] + 1;
}
const bits = (mask) => indexes[mask];
const total = {examples: 0, assignments: 0, bare: 0, ordinary: 0};
const remaining = [];
const mateP = process.argv.includes('--adjacent-p');

{
  const payload = JSON.parse(input.slice(input.indexOf('{')));
  if (payload.examples.length !== payload.counter.survivors) throw Error('Run the pair replay with --dump first.');
  for (const {adj, upper, profile} of payload.examples) {
    total.examples++;
    const h = adj.map(m => count[m]);
    const mate = mateP ? profile.findIndex(([b,c])=>b===10&&c===5)+1 : 7;
    if (!mate || upper[mate]!==10 || h[mate]!== (mateP ? 5 : 6)) throw Error('Invalid exact second mark.');
    const fixed = new Set([0, 1, 2, 3, 4, 5, 6, mate]);
    const lower = upper.map((b,i)=>(fixed.has(i) ? b : Math.max(6,h[i])));
    const constraints = [0, mate].map((mark)=>{
      const sel = bits(adj[mark]);
      let raw = 63 - 5*(10-sel.length) + 8;
      let effective = 63 - 78 + (10-h[mark]) + sel.reduce((sum,i)=>sum+7+h[i],0);
      for(let i=0;i<14;i++) {
        if(i===mark || adj[mark] & 1<<i) continue;
        const k = count[adj[i] & adj[mark]];
        raw += Math.max(0,k-2);
        effective += Math.max(0,2-k);
      }
      return [sel, Math.max(raw,effective)];
    });
    const b = [...upper];
    const c = i => b[i]-h[i];
    const noObstruction = (i,j) => i!==j && !(adj[i] & 1<<j) && !(adj[i]&adj[j]);

    function fits(mark, support, n, r, centered) {
      const s = bits(support);
      const floor = n===9 ? 52:63;
      let d=s.reduce((sum,i)=>sum+7-c(i),0);
      let E=centered;
      let B=5*(n-s.length)+s.reduce((sum,i)=>sum+b[i],0);
      if(B-E<floor) return false;
      for(let i=0;i<14;i++) {
        if(i===mark || support & 1<<i) continue;
        const k=count[adj[i]&support];
        d+=Math.max(0,2-k); E+=Math.max(0,k-2);
      }
      return B-E>=floor && 5*n+28-r-d>=floor;
    }

    function nearNine(mark, retaining, centered) {
      const old=adj[mark];
      if(fits(mark,old,9,retaining,centered)) return true;
      function extend(kept,r,E,maxAdd) {
        if(fits(mark,kept,10,r,E)) return true;
        let options=[];
        for(let i=0;i<14;i++) {
          if(i===mark || old & 1<<i || adj[i]&kept) continue;
          const mask=kept|1<<i;
          if(fits(mark,mask,10,r,E)) return true;
          if(maxAdd===2 && options.some(j=>!(adj[j]&1<<i)&&fits(mark,mask|1<<j,10,r,E))) return true;
          options.push(i);
        }
        return false;
      }
      if(extend(old,retaining,centered,1)) return true;
      if(count[old]<9 && extend(old,Math.max(0,retaining-1),centered-1,2)) return true;
      return bits(old).some(i=>extend(old ^ 1<<i,retaining,centered-1,2));
    }

    const pureByType = i => b[i]===10 || b[i]===9 && c(i)===6;
    const sameStar = (i,j)=>!!(adj[0]&1<<i)&&!!(adj[0]&1<<j) || !!(adj[mate]&1<<i)&&!!(adj[mate]&1<<j);
    function check() {
      total.assignments++;
      if(!b.every((grade,i)=>grade===10 ? fits(i,adj[i],10,c(i),8) : grade===9 ? nearNine(i,c(i),7) : true)) return;
      if(b[mate]!==10 || b[0]!==10 || c(0)!==4 || c(mate)!==(mateP?5:4)) throw Error('Mismatched exact vertex.');
      total.bare++;
      const ceiling=b.map((v,i)=>v===9?11-h[i]:v===8&&h[i]===2?10-h[i]:13-h[i]);
      const pure=b.map((v,i)=>pureByType(i));
      const dNeighborhood=b.reduce((mask,v,i)=>mask|(v===10&&c(i)===4?adj[i]:0),0);
      const lowGood=b.map((v,i)=>pure[i] || v===9 && c(i)===5 ||
        v===8 && c(i)===6 && !!(dNeighborhood&1<<i));
      for(let i=0;i<14;i++){
        const k=c(i), grade=b[i];
        if(pure[i]) ceiling[i]=k;
        if(grade===9 && !fits(i,adj[i],10,k,7)) lowGood[i]=true;
        if(grade===8 && !fits(i,adj[i],10,k,6)) ceiling[i]=Math.min(ceiling[i],k+2);
        if(grade===8 && !nearNine(i,k,6)) lowGood[i]=true;
        if(grade===7 && !fits(i,adj[i],10,k,5)) ceiling[i]=Math.min(ceiling[i],k+5);
        if(grade===7 && !nearNine(i,k,5)) ceiling[i]=Math.min(ceiling[i],k+2);
        if(grade===6 && !nearNine(i,k,4)) ceiling[i]=Math.min(ceiling[i],k+5);
        if(lowGood[i]) ceiling[i]=Math.min(ceiling[i],k);
      }
      function possibleExtra(i,j) {
        return !pure[i] && !pure[j] && !sameStar(i,j) && noObstruction(i,j);
      }
      let change=true;
      while(change) {
        change=false;
        for(let i=0;i<14;i++) {
          if(pure[i] || !lowGood[i]) continue;
          const candidates=b.flatMap((_,j)=>possibleExtra(i,j)?[j]:[]);
          if(candidates.some((j,k)=>candidates.slice(k+1).some(l=>noObstruction(j,l)&&!sameStar(j,l)))) continue;
          pure[i]=true; change=true;
        }
      }
      for(const mark of b.flatMap((v,i)=>v===10?[i]:[])) {
        const support=adj[mark];
        let ordinaryExcess=8;
        let cap=0;
        for(let j=0;j<14;j++) {
          if(j===mark || support & 1<<j) continue;
          const fixedCross=count[adj[j]&support];
          cap+=Math.min(2,fixedCross+bits(support).filter(i=>possibleExtra(i,j)).length);
          ordinaryExcess+=Math.max(0,fixedCross-2);
        }
        const zeros=b.flatMap((_,j)=>j!==mark && !(support&1<<j) && !(adj[j]&support) ? [j]:[]);
        const lowGoodNotPure=bits(support).filter(i=>lowGood[i]&&!pure[i]);
        const excessPairSlots = Math.min(Math.floor(zeros.length/2), lowGoodNotPure.filter(i=>zeros.some((j,k)=>
          possibleExtra(i,j)&&zeros.slice(k+1).some(l=>possibleExtra(i,l)&&noObstruction(j,l)&&!sameStar(j,l)))).length);
        const extraRestricted=Math.max(0,lowGoodNotPure.length-excessPairSlots);
        const sum=bits(support).reduce((sum,i)=>sum+ceiling[i]-Number(pure[i]),0);
        if(sum-extraRestricted<14*count[support]-54 +2*(13-count[support])-cap) return;
        let intrinsic=0;
        for(const i of bits(support)){
          const upperDegree=Math.min(b[i]===9?11:b[i]===8&&h[i]===2?10:13, h[i]+ceiling[i]+b.filter((_,j)=>possibleExtra(i,j)).length);
          intrinsic+=13-upperDegree+Number(pure[i]);
        }
        if(intrinsic+ordinaryExcess+extraRestricted>36) return;
      }
      total.ordinary++;
      remaining.push({adj,b:[...b],upper,profile,ceil:ceiling,pure});
    }

    const variable=b.flatMap((_,i)=>fixed.has(i)?[]:[i]);
    function assign(index) {
      if(constraints.some(([sel,needed])=>sel.reduce((sum,i)=>sum+b[i],0)<needed)) return;
      if(index===variable.length) return check();
      const i=variable[index];
      for(let n=upper[i];n>=lower[i];n--) {
        b[i]=n;
        assign(index+1);
      }
      b[i]=upper[i];
    }
    assign(0);
  }
}
console.log(JSON.stringify({total, remaining}));
