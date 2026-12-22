"use strict";
const fs=require('node:fs');
const raw = fs.readFileSync(process.argv[2]);
const encoding = raw[0] === 255 ? 'utf16le' : 'utf8';
const models = raw.toString(encoding).replace(/^\uFEFF/, '')
  .split(/\r?\n/).flatMap(line=>{
    const parts=line.match(/^survivor adj (\[[^\]]+\]) c (\[[^\]]+\]) exclusive (\[[^\]]+\])/);
    return parts?[{adj:JSON.parse(parts[1]), c:JSON.parse(parts[2]), F:JSON.parse(parts[3])}]:[];
  });
if(models.length!==84) throw new Error(`Expected 84 bare projections, got ${models.length}`);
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
const old=4094;
const bothW=bit(12)|bit(13);
const stats={models:models.length,noProbe:0,cover:0,ordinary:0,domination:0,remainder:0};
const remain=[];

function screen({adj,c,F}) {
  const h=adj.map(m=>pop[m]);
  const b=h.map((d,v)=>d+c[v]);
  const pure=b.map((bv,v)=>v===0|| bv===10&&c[v]===8||bv===11&&c[v]===7);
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
  let WIndependent=Boolean(adj[12]&adj[13]);
  const WCannotFormTriangle=()=>WIndependent||Boolean(adj[12]&bit(13));

  // extra === -2 means no append, -1 a nonbare low, otherwise an indicated nonbare high.
  function probe(v, extra, forbidBoth=false) {
    const enlarged=extra!==-2;
    const oldHigh=adj[v]|(extra>=0?bit(extra):0);
    const start=b[v]+Number(enlarged);
    const startHigh=pop[oldHigh];
    let best=99;
    for(const o of options){
      const {I,chosen,hh,t,bare,delta,excess,shortage}=o;
      if((chosen&bit(v)) || (forbidBoth && (chosen&bothW)===bothW))continue;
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
        if(enlarged||forbidBoth)return best;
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
    if(demand>8){stats.cover++;return;}
    if(!WIndependent && marked.some(v=>probe(v,-2,true)===99)){
      WIndependent=true;
      changed=true;
    }
    lowExtra=Array(12).fill(false); highExtra=Array.from({length:12},()=>[]);
    for(let s=1;s<12;++s){
      if(pure[s])continue;
      lowExtra[s]=probe(s,-1)<99;
      highExtra[s]=[12,13].filter(w=>!(adj[s]&bit(w))&&!(adj[s]&adj[w])&&!pure[w]&&probe(s,w)<99);
      if(lowExtra[s])continue;
      if(highExtra[s].length===2&&!WCannotFormTriangle()){
        if(ord[s]>b[s]+2){ord[s]=b[s]+2;changed=true;}
      }else{
        pure[s]=true; ord[s]=b[s]; changed=true;
      }
    }
    if([12,13].some(w=>!(adj[w]&old)&&!highExtra.some(xs=>xs.includes(w)))){stats.domination++;return;}
    const rootCost=vertices(old).reduce((sum,v)=>sum+13-ord[v]+Number(pure[v]),0);
    const rootExcess=9+[12,13].reduce((sum,w)=>sum+pos(pop[adj[w]&old]-2),0);
    if(rootCost+rootExcess>17*11-134){stats.ordinary++;return;}
  }
  stats.remainder++;
  remain.push({adj,c,F,b,pure,ord,WIndependent,lowExtra,highExtra});
}
for(const model of models)screen(model);
console.log(JSON.stringify(stats));
if(stats.remainder) throw new Error("Surviving ordinary projection");
