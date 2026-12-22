const fs=require('node:fs');
const data=fs.readFileSync(process.argv[2]);
const results=JSON.parse(data.toString(data[0]===255?'utf16le':'utf8').trim());
if(results.stats.ordinary!==results.remaining.length) throw Error('Incomplete exact-grade dump.');
const all=(1<<14)-1;
const masks=[[]], pop=new Uint8Array(1<<14);
for(let m=1;m<=all;m++){const bit=m&-m;masks.push([31-Math.clz32(bit),...masks[m^bit]]);pop[m]=pop[m^bit]+1;}
const bits=m=>masks[m];
const stats={rows:results.remaining.length, ordinaryCompletions:0, degreePass:0, terminalPass:0, survivors:0};
const details=[];
const limitArg = process.argv.find(arg => arg.startsWith('--limit='));
for(const {adj,b,ceil,pure,profile,cap} of (limitArg ? results.remaining.slice(0, Number(limitArg.slice(8))) : results.remaining)) {
  const c=b.map((v,i)=>v-pop[adj[i]]);
  const isEightTwo=(i)=>b[i]===8&&pop[adj[i]]===2;
  const ord=[...adj];
  const possible=[];
  for(let i=0;i<14;i++) for(let j=i+1;j<14;j++) {
    if(pure[i] || pure[j] || adj[i]&1<<j || adj[i]&adj[j]) continue;
    possible.push([i,j]);
  }
  function check() {
    stats.ordinaryCompletions++;
    const lowUpper=[...ceil];
    const high=ord.map(m=>pop[m]);
    const extra=high.map((v,i)=>v-pop[adj[i]]);
    for(let i=0;i<14;i++) {
      lowUpper[i]=Math.min(lowUpper[i],cap[i]-high[i]);
      if((b[i]===9||isEightTwo(i)) && extra[i]===2) {
        const [u,v]=bits(ord[i]^adj[i]);
        if(!(ord[u]&1<<v)) return;
      }
      if(lowUpper[i]<c[i] || lowUpper[i]===c[i] && extra[i]===1) return;
    }
    stats.degreePass++;

    function degreePossible() {
      for(let i=0;i<14;i++) if(lowUpper[i]<c[i] || lowUpper[i]===c[i] && extra[i]===1) return false;
      return true;
    }
    function isPure(i) {
      return pure[i] || lowUpper[i]===c[i]&&extra[i]===0 || lowUpper[i]===c[i]+1&&extra[i]===0;
    }
    function ordinaryFill() {
      const S = bits(adj[0]);
      const W = bits(all ^ (adj[0] | 1));
      const crossing = W.reduce((sum, i) => sum + Math.min(2, pop[ord[i] & adj[0]]), 0);
      const available = W.filter(i => pop[ord[i] & adj[0]] === 1 && !(adj[i] & adj[0]));
      const missing = S.filter(s => {
        if (isPure(s)) return true;
        if (lowUpper[s] > c[s]) return false;
        const own = available.filter(i => ord[i] & 1 << s);
        return !own.some((i, index) => own.slice(index + 1).some(j => ord[i] & 1 << j));
      }).length;
      return S.reduce((sum, i) => sum + (isPure(i) ? c[i] : lowUpper[i]), -missing) >= 44 - crossing;
    }
    if (!ordinaryFill()) return;
    function fits(mark,support,n,r,centeredBare,centeredOrdinary) {
      const list=bits(support);
      const floor=n===9?52:63;
      let B=5*(n-list.length)+list.reduce((sum,i)=>sum+b[i],0);
      let d=list.reduce((sum,i)=>sum+7-c[i],0);
      let e=centeredBare;
      let ordinary=centeredOrdinary+list.reduce((sum,i)=>sum+13-high[i]-(isPure(i)?c[i]:lowUpper[i])+Number(isPure(i)),0);
      const limit=n===9?19:36;
      if(B-e<floor || ordinary>limit) return false;
      const zeros=[];
      const lowGoodSlots=list.filter(i=>!isPure(i)&&lowUpper[i]===c[i]);
      for(const i of bits(all ^ (support|1<<mark))) {
        const k=pop[adj[i]&support], kOrd=pop[ord[i]&support];
        e+=Math.max(0,k-2); d+=Math.max(0,2-k);
        ordinary+=Math.max(0,kOrd-2);
        if(k===0 && kOrd===1) {
          const [s]=bits(ord[i]&support);
          if(lowGoodSlots.includes(s)) zeros.push([i,s]);
        }
      }
      let capable=0;
      for(const s of lowGoodSlots) {
        const candidates=zeros.filter(([,slot])=>s===slot).map(([i])=>i);
        if(candidates.some((i,j)=>candidates.slice(j+1).some(k=>(ord[i]&1<<k)!==0))) capable++;
      }
      ordinary+=lowGoodSlots.length-capable;
      return B-e>=floor && 5*n+28-r-d>=floor && ordinary<=limit;
    }
    function growNine(mark,original,r,centeredBare,centeredOrdinary) {
      if(fits(mark,original,9,r,centeredBare,centeredOrdinary)) return true;
      const candidates=bits(all ^ (original|1<<mark));
      function choose(kept,low,E,O,limit) {
        if(fits(mark,kept,10,low,E,O)) return true;
        const prior=[];
        for(const i of candidates) {
          if(ord[i]&kept) continue;
          const next=kept|1<<i;
          if(fits(mark,next,10,low,E,O)) return true;
          if(limit===2&&prior.some(j=>!(ord[i]&1<<j)&&fits(mark,next|1<<j,10,low,E,O))) return true;
          prior.push(i);
        }
        return false;
      }
      if(choose(original,r,centeredBare,centeredOrdinary,1)) return true;
      if(pop[original]<9 && choose(original,Math.max(0,r-1),centeredBare-1,centeredOrdinary-1,2)) return true;
      return bits(original).some(i=>choose(original^1<<i,r,centeredBare-1,centeredOrdinary-1,2));
    }
    function shortBare(mark, start=b[mark], original=adj[mark], initialOrdinary=start) {
      if (start > 10) return false;
      const old=adj[mark];
      const explored=new Set();
      function visit(n,support,retained) {
        const key=(n*8+retained)*(1<<14)+support;
        if(explored.has(key)) return false;
        explored.add(key);
        const E=Math.max(0,retained+pop[old&support]-2);
        const O=Math.max(0,retained+pop[ord[mark]&support]-2,initialOrdinary-(n-start)-2);
        if(n===8 && O + bits(support).reduce((sum,i)=>sum+13-high[i]-(isPure(i)?c[i]:lowUpper[i])+Number(isPure(i)),0) <= 2) return true;
        if(n>=9 && fits(mark,support,n,retained,E,O)) return true;
        if(n===10) return false;
        const candidates=bits(all ^ (support|1<<mark));
        function advance(kept,r,maxNew) {
          if(visit(n+1,kept,r)) return true;
          const previous=[];
          for(const i of candidates) {
            if(ord[i]&kept) continue;
            const next=kept|1<<i;
            if(visit(n+1,next,r)) return true;
            if(maxNew===2&&previous.some(j=>!(ord[i]&1<<j)&&visit(n+1,next|1<<j,r))) return true;
            previous.push(i);
          }
          return false;
        }
        if(advance(support,retained,1)) return true;
        if(pop[support]<n && advance(support,Math.max(0,retained-1),2)) return true;
        return bits(support).some(i=>advance(support^1<<i,retained,2));
      }
      return visit(start,original,c[mark]);
    }
    let changing=true;
    while(changing) {
      changing=false;
      for(let i=0;i<14;i++){
        let limit=lowUpper[i];
        const old=adj[i];
        if(b[i]===10 && !fits(i,old,10,c[i],8,8)) return;
        if(b[i]===9 && !growNine(i,old,c[i],7,7)) return;
        if(b[i]===9 && limit>c[i] && !fits(i,old,10,c[i],7,8)) limit=c[i];
        if(b[i]===8 && limit>c[i]+2 && !fits(i,old,10,c[i],6,8)) limit=c[i]+2;
        if(b[i]===8 && limit>c[i] && !growNine(i,old,c[i],6,7)) limit=c[i];
        if(b[i]===7 && limit>c[i]+5 && !fits(i,old,10,c[i],5,8)) limit=c[i]+5;
        if(b[i]===7 && limit>c[i]+2 && !growNine(i,old,c[i],5,7)) limit=c[i]+2;
        if(b[i]===6 && limit>c[i]+5 && !growNine(i,old,c[i],4,7)) limit=c[i]+5;
        const highExtras=bits(ord[i]^adj[i]);
        for(let k=1;k<=Math.min(3,highExtras.length);k++) {
          function choices(bottom,mask,missing) {
            if(missing===0) {
              const n=b[i]+k;
              return n>10 || !shortBare(i,n,old|mask,n);
            }
            return highExtras.slice(bottom).some((j,offset)=>
              !(ord[j]&mask) && choices(bottom+offset+1,mask|1<<j,missing-1));
          }
          if(choices(0,0,k)) return;
        }
        if(limit>=c[i]+2 && !shortBare(i,b[i]+2,old,b[i]+2) &&
          highExtras.some(j=>!shortBare(i,b[i]+2,old|1<<j,b[i]+2))) limit=c[i]+1;
        if(limit<lowUpper[i]) {lowUpper[i]=limit;changing=true;if(!degreePossible()) return;}
      }
    }
    if(!degreePossible() || !ordinaryFill()) return;
    if(b.some((grade,i)=>grade<=8&&!shortBare(i))) return;
    stats.terminalPass++;
    stats.survivors++;
    details.push({adj,ord:[...ord],b,c,ceil,lowUpper:lowUpper.map((v,i)=>isPure(i)?c[i]:v),profile});
  }
  function complete(pos) {
    if(pos===possible.length) return check();
    complete(pos+1);
    const [i,j]=possible[pos];
    if((ord[i]&ord[j]) & (adj[i]|adj[j])) return;
    const bound=i=> cap[i]-c[i];
    if(pop[ord[i]]>=bound(i) || pop[ord[j]]>=bound(j)) return;
    const common=ord[i]&ord[j];
    if(bits(common).some(k=>(ord[k]&common)!==0)) return;
    ord[i]|=1<<j;ord[j]|=1<<i;
    complete(pos+1);
    ord[i]^=1<<j;ord[j]^=1<<i;
  }
  complete(0);
}
console.log(JSON.stringify({stats,details}));
