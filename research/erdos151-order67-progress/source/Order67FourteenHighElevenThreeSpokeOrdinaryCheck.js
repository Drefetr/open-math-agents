"use strict";
const fs=require('node:fs');
const [inputPath, outputPath, scope] = process.argv.slice(2);
if (scope && scope !== '--through-thirteen') throw new Error(`Unknown scope ${scope}`);
const terminalLimit = scope ? 13 : 11;
const expectedModels = scope ? 30 : 26;
const expectedRemainder = scope ? 9 : 5;
const input = fs.readFileSync(inputPath);
const encoding = input[0] === 255 && input[1] === 254 ? 'utf16le' : 'utf8';
const models = input.toString(encoding).trim().split(/\r?\n/).flatMap(line=>{
  const parts=line.match(/^survivor adj (\[[^\]]+\]) c (\[[^\]]+\]) exclusive (\[[^\]]+\])/);
  return parts?[{adj:JSON.parse(parts[1]),c:JSON.parse(parts[2]),F:JSON.parse(parts[3])}]:[];
});
if (models.length !== expectedModels) throw new Error(`Expected ${expectedModels} bare projections, got ${models.length}`);
const rootHigh=(1<<9)-2;
const ordinaryCap=53;
const bareCapacity=20;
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
const old=rootHigh;
const W=[9,10,11,12,13];
const omittedW=W.filter(v=>!(rootHigh&bit(v)));
const pairs=W.flatMap((v,i)=>W.slice(i+1).map(w=>[v,w]));
const stats={models:models.length,noProbe:0,cover:0,ordinary:0,domination:0,remainder:0};
const remain=[];

function screen({adj,c,F}) {
  const h=adj.map(m=>pop[m]);
  const b=h.map((d,v)=>d+c[v]);
  const pure=b.map((bv,v)=>(v===0 || terminalLimit===11 && bv===11) || (old&bit(v)) && (bv===10&&c[v]===6 || bv===9&&c[v]===7));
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
  const independent=new Set(pairs.filter(([u,v])=>adj[u]&adj[v] || (rootHigh&bit(u)) && (rootHigh&bit(v))).map(([u,v])=>bit(u)|bit(v)));
  const canTriangle=(u,v)=>!independent.has(bit(u)|bit(v))&&!(adj[u]&bit(v));

  // -2 is no append, -1 one nonbare low, -3 two nonadjacent nonbare lows, otherwise a nonbare high.
  function probe(v, extra, forbidden=0) {
    const enlarged=extra!==-2;
    const lowAdded=extra===-4?3:extra===-3?2:extra===-1?1:0;
    const oldHigh=adj[v]|(extra>=0?bit(extra):0);
    const start=b[v]+(lowAdded||Number(enlarged));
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
      for(let n=Math.max(9,start+lost,t);n<=(extra===-2&&(old&bit(v))&&b[v]===10&&c[v]===6?10:terminalLimit);++n){
        const moves=n-start;
        if(t>startHigh+2*moves-lost)continue;
        const r=pos(c[v]-moves+lost);
        if(r+t>n)continue;
        const ordinaryLow=pos(c[v]+lowAdded-moves+lost);
        if(t+ordinaryLow>n)continue;
        const additional=extra>=0?Number(Boolean(chosen&bit(extra))):0;
        const center=pos(hh[v]+r-2);
        const ordinaryExcess=outsideExcess+pos(hh[v]+ordinaryLow+additional-2);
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
  let lowExtra=[], highExtra=[], terminalF=[];
  while(changed){
    changed=false;
    const finalF=F.slice();
    for(const v of marked){
      const best=probe(v,-2);
      if(best===99){stats.noProbe++;return;}
      finalF[v]=Math.max(best,finalF[v]);
    }
    terminalF=finalF;
    const demand=finalF.reduce((sum,f,v)=>sum+pos(f-((rootHigh&bit(v))?3:0)),0);
    if(demand>bareCapacity){stats.cover++;return;}
    for(const [u,v] of pairs){
      const pair=bit(u)|bit(v);
      if(!independent.has(pair) && !(adj[u]&bit(v)) && marked.some(w=>probe(w,-2,pair)===99)){
        independent.add(pair);changed=true;
      }
    }
    const possibleHigh=Array.from({length:14},()=>Array(14).fill(false));
    function possible(u,v) {
      if(pure[u]||pure[v]||(rootHigh&bit(u))&&(rootHigh&bit(v)))return false;
      if(adj[u]&bit(v)||adj[u]&adj[v]||independent.has(bit(u)|bit(v)))return false;
      return probe(u,v)<99 && probe(v,u)<99;
    }
    for(let u=1;u<14;++u)for(let v=u+1;v<14;++v){
      possibleHigh[u][v]=possibleHigh[v][u]=possible(u,v);
    }
    lowExtra=Array(14).fill(false);
    highExtra=Array.from({length:14},()=>[]);
    for(let s=1;s<14;++s){
      if(pure[s])continue;
      highExtra[s]=possibleHigh[s].flatMap((yes,v)=>yes?[v]:[]);
      lowExtra[s]=!((old&bit(s))&&b[s]===8&&c[s]===7)&&probe(s,-1)<99;
      if(lowExtra[s]){
        const lowCap=probe(s,-3)===99?2:probe(s,-4)===99?5:13;
        const cap=b[s]+highExtra[s].length+lowCap;
        if(ord[s]>cap){ord[s]=cap;changed=true;}
        continue;
      }
      const usable=highExtra[s].filter(w=>highExtra[s].some(v=>possibleHigh[v][w]));
      highExtra[s]=usable;
      if(usable.length){
        if(ord[s]>b[s]+usable.length){ord[s]=b[s]+usable.length;changed=true;}
      }else{
        pure[s]=true;ord[s]=b[s];changed=true;
      }
    }
    const rootCost=vertices(rootHigh).reduce((sum,v)=>sum+13-ord[v]+Number(pure[v]),0);
    const rootExcess=9+omittedW.reduce((sum,w)=>sum+pos(pop[adj[w]&rootHigh]-2),0);
    if(rootCost+rootExcess>ordinaryCap){stats.ordinary++;return;}
  }
  stats.remainder++;
  remain.push({adj,c,F:terminalF,b,pure,ord,independent:[...independent],lowExtra,highExtra});
}
for(const model of models)screen(model);
console.log(JSON.stringify(stats));

if (remain.length !== expectedRemainder) throw new Error(`Expected ${expectedRemainder} projected cuts, got ${remain.length}`);
fs.writeFileSync(outputPath, JSON.stringify(remain));
