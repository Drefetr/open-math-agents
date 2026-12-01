"use strict";
const fs=require('node:fs');
const input = fs.readFileSync(process.argv[2]);
const encoding = input[0] === 255 && input[1] === 254 ? 'utf16le' : 'utf8';
const models = input.toString(encoding).trim()
  .split(/\r?\n/).flatMap(line=>{
    const parts=line.match(/^survivor adj (\[[^\]]+\]) c (\[[^\]]+\]) exclusive (\[[^\]]+\])/);
    return parts?[{adj:JSON.parse(parts[1]), c:JSON.parse(parts[2]), F:JSON.parse(parts[3])}]:[];
  });
if(models.length!==119) throw new Error(`Expected 119 bare projections, got ${models.length}`);
const all=(1<<14)-1;
const pop=new Uint8Array(all+1);
for(let mask=1;mask<=all;++mask)pop[mask]=pop[mask>>1]+(mask&1);
const bit=v=>1<<v;
const pos=x=>Math.max(0,x);
const vertices=mask=>{
  const result=[];
  for(let m=mask;m;m&=m-1)result.push(31-Math.clz32(m&-m));
  return result;
};
const floor={9:52,10:63,11:74,12:84,13:95};
const old=1022;
const W=[10,11,12,13];
const pairs=W.flatMap((v,i)=>W.slice(i+1).map(w=>[v,w]));
const stats={models:models.length,noProbe:0,cover:0,ordinary:0,domination:0,remainder:0};

function screen({adj,c,F}) {
  const h=adj.map(m=>pop[m]);
  const b=h.map((d,v)=>d+c[v]);
  const pure=b.map((bv,v)=>v===0 || (old&bit(v)) && (bv===10 || bv===9&&c[v]===7));
  const ord=b.map((bv,v)=>pure[v]?bv:13);
  const options=[];
  function collect(left,chosen){
    if(!left){
      const I=vertices(chosen), outside=vertices(all^chosen);
      const hh=adj.map(a=>pop[a&chosen]);
      options.push({I,chosen,hh,t:I.length,
        bare:I.reduce((sum,v)=>sum+b[v],0),
        delta:I.reduce((sum,v)=>sum+8-c[v],0),
        excess:outside.reduce((sum,v)=>sum+pos(hh[v]-2),0),
        shortage:outside.reduce((sum,v)=>sum+pos(2-hh[v]),0)});
      return;
    }
    const v=left&-left;
    left^=v;
    collect(left,chosen);
    collect(left&~adj[31-Math.clz32(v)],chosen|v);
  }
  collect(all,0);
  const independent=new Set(pairs.filter(([u,v])=>adj[u]&adj[v]).map(([u,v])=>bit(u)|bit(v)));
  const canTriangle=(u,v)=>!independent.has(bit(u)|bit(v))&&!(adj[u]&bit(v));

  // extra === -2 means no append, -1 a nonbare low, otherwise an indicated nonbare high.
  function probe(v, extra, forbidden=0) {
    const enlarged=extra!==-2;
    const oldHigh=adj[v]|(extra>=0?bit(extra):0);
    const start=b[v]+Number(enlarged);
    const startHigh=pop[oldHigh];
    let best=99;
    for(const o of options){
      const {I,chosen,hh,t,bare,delta,excess,shortage}=o;
      if((chosen&bit(v)) || (forbidden && (chosen&forbidden)===forbidden))continue;
      const lost=startHigh-pop[oldHigh&chosen];
      const outsideExcess=excess-pos(hh[v]-2);
      const outsideShort=shortage-pos(2-hh[v]);
      const pureCount=I.reduce((sum,j)=>sum+Number(pure[j]),0);
      const degreeCost=I.reduce((sum,j)=>sum+13-ord[j],0);
      for(let n=Math.max(9,start+lost,t);n<=13;++n){
        const moves=n-start;
        if(t>startHigh+2*moves-lost)continue;
        const r=pos(c[v]-moves+lost);
        if(r+t>n)continue;
        const additional=extra>=0?Number(Boolean(chosen&bit(extra))):extra===-1?Number(lost===moves):0;
        if(extra===-1&&additional&&r+t===n)continue;
        const center=pos(hh[v]+r-2);
        const ordinaryExcess=outsideExcess+pos(hh[v]+r+additional-2);
        if(degreeCost+pureCount+ordinaryExcess>17*n-134)continue;
        if(bare+5*(n-t)-outsideExcess-center<floor[n])continue;
        const budget=5*n+28+t-r-delta-floor[n];
        if(outsideShort>budget)continue;
        best=Math.min(best,pos(r-budget));
        if(enlarged||forbidden)return best;
        if(!best)break;
      }
      if(!best)break;
    }
    return best;
  }

  const marked=Array.from({length:13},(_,i)=>i+1).filter(v=>b[v]>=7);
  let changed=true;
  let lowExtra=[], highExtra=[];
  while(changed){
    changed=false;
    const finalF=F.slice();
    for(const v of marked){
      const best=probe(v,-2);
      if(best===99){stats.noProbe++;return;}
      finalF[v]=Math.max(best,finalF[v]);
    }
    const demand=finalF.reduce((sum,f,v)=>sum+pos(f-((old&bit(v))?3:0)),0);
    if(demand>16){stats.cover++;return;}
    for(const [u,v] of pairs){
      const pair=bit(u)|bit(v);
      if(!independent.has(pair) && !(adj[u]&bit(v)) && marked.some(w=>probe(w,-2,pair)===99)){
        independent.add(pair);changed=true;
      }
    }
    lowExtra=Array(10).fill(false); highExtra=Array.from({length:10},()=>[]);
    for(let s=1;s<10;++s){
      if(pure[s])continue;
      lowExtra[s]=probe(s,-1)<99;
      highExtra[s]=W.filter(w=>!(adj[s]&bit(w))&&!(adj[s]&adj[w])&&!pure[w]&&probe(s,w)<99);
      if(lowExtra[s])continue;
      const usable=highExtra[s].filter(w=>highExtra[s].some(v=>v!==w&&canTriangle(v,w)));
      highExtra[s]=usable;
      if(usable.length){
        if(ord[s]>b[s]+usable.length){ord[s]=b[s]+usable.length;changed=true;}
      }else{
        pure[s]=true;ord[s]=b[s];changed=true;
      }
    }
    const onlyLow=W.filter(w=>!(adj[w]&old)&&!highExtra.some(xs=>xs.includes(w)));
    const attach=[];
    function lowDomination(i){
      if(i===onlyLow.length) return true;
      const v=onlyLow[i];
      for(let mask=1;mask<=3;++mask){
        if(pure[v]&&pop[mask]>c[v])continue;
        if(onlyLow.slice(0,i).some((w,j)=>
          (adj[v]&bit(w))&&(attach[j]&mask) ||
          (mask!==3&&attach[j]===mask&&independent.has(bit(v)|bit(w)))))continue;
        if(mask!==3&&attach.filter(m=>m===mask).length>=2)continue;
        attach[i]=mask;
        if(lowDomination(i+1)) return true;
      }
      attach.length=i;
      return false;
    }
    if(!lowDomination(0)){stats.domination++;return;}
    const rootCost=vertices(old).reduce((sum,v)=>sum+13-ord[v]+Number(pure[v]),0);
    const rootExcess=9+W.reduce((sum,w)=>sum+pos(pop[adj[w]&old]-2),0);
    if(rootCost+rootExcess>17*11-134){stats.ordinary++;return;}
  }
  stats.remainder++;
}
for(const model of models)screen(model);
console.log(JSON.stringify(stats));
if (stats.remainder !== 0) throw new Error('Surviving ordinary projection');
