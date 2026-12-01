"use strict";

const assert = require('node:assert/strict');
const nHigh = 14;
const all = (1 << nHigh) - 1;
const pop = new Uint8Array(1 << nHigh);
for (let mask = 1; mask < pop.length; ++mask) pop[mask] = pop[mask >>> 1] + (mask & 1);
const bit = v => 1 << v;
const pos = n => Math.max(0, n);
const floor = {9:52,10:63,11:74,12:84,13:95};
function ids(mask) {
  const vertices = [];
  for (let bits=mask; bits; bits&=bits-1) vertices.push(31-Math.clz32(bits & -bits));
  return vertices;
}
function maskOf(vertices) { return vertices.reduce((mask,v) => mask | bit(v),0); }
const scopes = {};
for (const n of [12, 13]) {
  const moves = n - 11;
  for (let lostHigh=0; lostHigh<=moves; ++lostHigh) {
    for (let lostLow=0; lostLow<=3 && lostHigh+lostLow<=moves; ++lostLow) {
      for (let entrant=0; entrant<=5 && entrant<=moves+lostHigh+lostLow; ++entrant) {
        if(n===13 && entrant<5-lostLow) continue;
        scopes[`${n}-${lostHigh}-${lostLow}-${entrant}`] = {n, r:3-lostLow, kept:8-lostHigh, entrant, lostHigh};
      }
    }
  }
}
const tightScopes = new Set(['12-0-0-0', '12-0-0-1', '12-0-1-0', '12-0-1-1']);
const pureScopes = new Set(['12-0-1-2', '12-1-0-0', '12-1-0-1', '12-1-0-2']);
const expected = {
  '13-0-2-3': [26, 247, 494, 128, 326, 2, 0, 32],
  '13-0-2-4': [188, 188, 188, 24, 82, 2, 0, 29],
  '13-1-1-4': [30, 40, 80, 35, 223, 0, 0, 999],
  '12-0-0-0': [1, 10, 910, 10, 10, 0, 0, 999],
  '12-0-0-1': [98, 5287, 81163, 3922, 8585, 18, 0, 23],
  '12-0-1-0': [14, 756, 52440, 591, 694, 0, 0, 999],
  '12-0-1-1': [470, 50998, 579518, 29536, 125877, 127, 0, 22],
  '12-0-1-2': [3246, 145115, 427420, 55332, 115790, 218, 0, 20],
  '12-1-0-0': [0, 0, 0, 0, 0, 0, 0, 999],
  '12-1-0-1': [13, 4, 988, 24, 96, 0, 0, 999],
  '12-1-0-2': [421, 3589, 58019, 5760, 44935, 0, 0, 999],
};

function replay(scope) {
  const {n,r,kept,entrant,lostHigh} = scopes[scope];
  const tight = tightScopes.has(scope) || pureScopes.has(scope);
  const pureRoot = pureScopes.has(scope);
  const envelope = tight ? 16 : 17;
  const elevenMaxLow = tight ? 4 : 5;
  const domains = Array.from({length: 14}, (_, high) =>
    Array.from({length: 9}, (_, i) => 8 - i).filter(low => {
      const bare = low + high;
      return bare >= 6 && bare <= 11 && bare + low <= envelope &&
        (bare !== 11 || (low >= 3 && low <= elevenMaxLow));
    }));
  const t = kept+entrant;
  const outside = Array.from({length:13-t}, (_,i)=>t+1+i);
  const old = Array.from({length:kept},(_,i)=>i+1);
  const pair = Array.from({length:entrant},(_,i)=>kept+1+i);
  const original = [...old, ...outside.slice(0,lostHigh)];
  const selected = [...old, ...pair];
  const W=[...pair,...outside.slice(lostHigh)];
  const selectedMask = maskOf(selected);
  const originalMask = maskOf(original);
  const c=Array(14).fill(0), h=Array(14).fill(0), graph=Array(14).fill(0), types=Array(14).fill(-1);
  c[0]=3;
  h[0]=8;
  graph[0]=originalMask;
  const center=kept+r-2;
  const deficitLimit=5*n+28+t-r-floor[n];
  const lossLimit=5*n+5*t-floor[n]-center;
  const coverLimit=5*(n-t)-r+(n===12?3:0);
  const stats={profiles:0,cuts:0,completions:0,pretyped:0,typed:0,probe:0,coverage:0,minimumCover:999,intrinsicFail:0};
  const examples=[];

  function oldSixSpokeTen(v) {
    return pureRoot && original.includes(v) && c[v] === 6 && h[v] === 4;
  }
  function pureOld(v) {
    return (pureRoot && v === 0) || oldSixSpokeTen(v) ||
      (tight && original.includes(v) && c[v] === 7 && h[v] === 2);
  }
  function xy(v) { const b=h[v]+c[v]; return b===10&&c[v]===8||b===11&&c[v]===7; }

  let currentSupports=[];
  let supportData=[];
  let representative=[];
  function buildSupports() {
    const groups=[[0]];
    for (const v of old) {
      const group=groups.slice(1).find(g=>c[g[0]]===c[v]&&graph[g[0]]===graph[v]);
      if (group) group.push(v); else groups.push([v]);
    }
    representative=Array.from({length:14},(_,i)=>i);
    for (const group of groups) for (const v of group) representative[v]=group[group.length-1];
    for (let v=kept+1;v<14;++v) groups.push([v]);
    currentSupports=[];
    function visit(i, chosen) {
      if(i===groups.length){currentSupports.push(chosen);return;}
      visit(i+1,chosen);
      const group=groups[i];
      if(graph[group[0]]&chosen)return;
      let plus=chosen;
      for(const v of group){plus|=bit(v);visit(i+1,plus);}
    }
    visit(0,0);
    supportData=currentSupports.map(mask=>{
      const chosen=ids(mask), omitted=ids(all^mask);
      const hh=graph.map(row=>pop[row&mask]);
      return {mask,chosen,hh,t:chosen.length,
        excess:omitted.reduce((sum,w)=>sum+pos(hh[w]-2),0),
        shortage:omitted.reduce((sum,w)=>sum+pos(2-hh[w]),0)};
    });
  }
  function evaluateProbes(delta, lambda) {
    const grade = c.map((cv,v)=>cv+h[v]);
    const wanted=ids(all ^ 1).filter(v=>grade[v]>=7&&representative[v]===v);
    const F=grade.map((b,v)=>v===0||b<7 ? 0 : Infinity);
    function needed(bounds) {
      return bounds.reduce((sum,f,v)=>sum+pos(f-((selectedMask&bit(v))?1:0)*(14-n)),0);
    }
    const intrinsic=c.map((cv,v)=>v===0 ? 0 : grade[v]===10&&cv===8 ? 2 : grade[v]===11&&cv===7 ? 4 : 0);
    if(needed(intrinsic)>coverLimit){ stats.intrinsicFail++; return; }

    function inspect({mask,t,chosen,hh,excess,shortage}) {
      let deficit=0,raw=0,ordinary=0;
      for(const v of chosen) {deficit+=8-c[v];raw+=grade[v];if(pureOld(v))ordinary+=14-grade[v];}
      for(const v of wanted) {
        if(mask&bit(v)||F[v]===intrinsic[v]) continue;
        const lost=h[v]-hh[v];
        const outsideExcess=excess-pos(hh[v]-2);
        const outsideShort=shortage-pos(2-hh[v]);
        for(let n=Math.max(9,grade[v]+lost,t);n<=(oldSixSpokeTen(v)?10:13);++n) {
          const steps=n-grade[v];
          if(t>h[v]+2*steps-lost) continue;
          const r=pos(c[v]-steps+lost);
          if(r+t>n) continue;
          const excess=outsideExcess+pos(hh[v]+r-2);
          if(raw+5*(n-t)-excess<floor[n] || (tight && ordinary+excess>17*n-134)) continue;
          const budget=5*n+28+t-r-deficit-floor[n];
          if(outsideShort>budget) continue;
          F[v]=Math.min(F[v],pos(r-budget));
        }
      }
    }
    for(const data of supportData) inspect(data);
    for(const v of old) F[v]=F[representative[v]];
    if(F.some(x=>!Number.isFinite(x))) return;
    stats.probe++;
    const cover=F.reduce((sum,f,v)=>sum+pos(f-((selectedMask&bit(v))?1:0)*(14-n)),0);
    stats.minimumCover=Math.min(stats.minimumCover,cover);
    if(cover>coverLimit) return;
    stats.coverage++;
    const example={delta,lambda,graph:[...graph],c:[...c],h:[...h],F,cover};
    if(examples.length<24) examples.push(example);
  }

  function genericKnownOptions() {
    const marked=old.filter(v=>h[v]+c[v]>=7 && representative[v]===v);
    if (!marked.length) return [];
    const minimum=marked.map(()=>new Int16Array(1<<outside.length).fill(120));
    const maximumW=new Uint8Array(1<<outside.length);
    for(let mask=1;mask<maximumW.length;++mask) {
      const isolated=mask&-mask;
      maximumW[mask]=maximumW[mask^isolated]+c[outside[31-Math.clz32(isolated)]];
    }
    function inspect({mask,t,hh,shortage,excess}) {
      const outsideMask=mask>>(tRoot+1);
      let selected=mask;
      let highSum=0, fixedC=0, ordinary=0;
      while(selected) {
        const id=31-Math.clz32(selected&-selected);
        selected&=selected-1;
        highSum+=h[id];
        if(id<=tRoot){
          fixedC+=c[id];
          if(pureOld(id))ordinary+=14-h[id]-c[id];
        }
      }
      for(let i=0;i<marked.length;++i) {
        const v=marked[i];
        if(mask&bit(v)||minimum[i][0]<=0||minimum[i][outsideMask]<=0) continue;
        const grade=h[v]+c[v], lost=h[v]-hh[v];
        const offShort=shortage-pos(2-hh[v]);
        const offExtra=excess-pos(hh[v]-2);
        let required=minimum[i][outsideMask];
        for(let n=Math.max(9,t,grade+lost);n<=(oldSixSpokeTen(v)?10:13);++n) {
          const moves=n-grade;
          if(t>h[v]+2*moves-lost) continue;
          const r=pos(c[v]-moves+lost);
          if(r+t>n) continue;
          if(tight && ordinary+offExtra+pos(hh[v]+r-2)>17*n-134)continue;
          const cap=5*n+28+t-r-floor[n]-offShort;
          const needRaw=floor[n]+offExtra+pos(hh[v]+r-2)-5*(n-t)-highSum;
          const need=Math.max(8*t-cap,needRaw)-fixedC;
          if(need<required && need<=maximumW[outsideMask]) required=need;
        }
        minimum[i][outsideMask]=required;
      }
    }
    const tRoot=t;
    for(const data of supportData) inspect(data);
    const groups=[];
    for(const table of minimum) {
      if(table[0]<=0) continue;
      const choices=[];
      for(let mask=0;mask<table.length;++mask) {
        if(table[mask]>maximumW[mask]) continue;
        choices.push({chosen:ids(mask).map(i=>outside[i]),required:table[mask]});
      }
      if(!choices.length) return null;
      groups.push(choices);
    }
    return groups;
  }

  function completed(delta, lambda) {
    stats.completions++;
    const unknown=[];
    for(const w of outside) {
      h[w]=pop[graph[w]];
      if(!domains[h[w]].length) return;
      c[w]=domains[h[w]][0];
      unknown.push(w);
    }
    const oldDomains=new Map(original.filter(v=>outside.includes(v)).map(v=>[v,domains[h[v]].filter(cv=>h[v]+cv<=10 && h[v]+2*cv<=16 && cv<=7)]));
    for(const [v,options] of oldDomains){
      if(!options.length)return;
      c[v]=options[0];
    }
    const oldTens=old.filter(oldSixSpokeTen);
    function localTens() {
      for(const v of oldTens) {
        const mates=W.filter(w=>graph[v]&bit(w));
        if(mates.reduce((sum,w)=>sum+h[w]+c[w],0)<30) return false;
        if(mates.reduce((sum,w)=>sum+8-c[w],0)>8) return false;
      }
      return true;
    }
    if(!localTens())return;
    buildSupports();
    const generic=genericKnownOptions();
    if(!generic) return;
    stats.pretyped++;
    unknown.sort((u,v)=>domains[h[u]].length-domains[h[v]].length);
    function assign(i) {
      if(!generic.every(choices=>choices.some(({chosen,required})=>chosen.reduce((sum,v)=>sum+c[v],0)>=required))) return;
      if(i===unknown.length) {
        if(!localTens())return;
        if(n===12&&lostHigh&&pureOld(outside[0])&&pair.some(v=>!(graph[outside[0]]&bit(v))))return;
        for(const v of ids(all)) {
          if(h[v]+c[v]!==11) continue;
          if(c[v]<3) return;
          for(const w of ids(graph[v])) {
            if(h[w]+c[w]===11 && c[v]+c[w]<8) return;
            if((c[v]<=3 && xy(w)) || (c[v]===4 && h[w]+c[w]===11 && c[w]===7)) return;
          }
        }
        stats.typed++;
        evaluateProbes(delta,lambda);
        return;
      }
      const w=unknown[i];
      const options=oldDomains.get(w) ?? domains[h[w]];
      for(const cw of options) { c[w]=cw; assign(i+1); }
      c[w]=options[0];
    }
    assign(0);
  }

  function finishCut(delta, lambda) {
    stats.cuts++;
    const optional=[];
    for(const u of outside) for(const v of outside) if(u<v && !(graph[u]&graph[v])) optional.push([u,v]);
    function visit(i) {
      if(i===optional.length){ completed(delta,lambda); return; }
      visit(i+1);
      const [u,v]=optional[i];
      if(graph[u]&graph[v]) return;
      graph[u]|=bit(v);
      graph[v]|=bit(u);
      visit(i+1);
      graph[u]^=bit(v);
      graph[v]^=bit(u);
    }
    visit(0);
  }

  function cut(delta, lambda) {
    const maxExcess=lossLimit+delta-lambda;
    if(maxExcess<0) return;
    if(old.some(xy)) return;
    const requiredShortage=deficitLimit-delta;
    const col=Array(outside.length).fill(0);
    const prior=Array(outside.length).fill(0);
    const row=Array(14).fill(0);
    const sizes=selected.map(v=>h[v]-(v<=kept ? 1 : 0));
    const suffix=Array(t+1).fill(0);
    for(let i=t-1;i>=0;--i) suffix[i]=sizes[i]+suffix[i+1];
    if(pos(2*outside.length-suffix[0])>requiredShortage) return;
    stats.profiles++;
    if(process.env.PROFILE_ELEVEN_THREE && stats.profiles%50===0) console.error(scope,stats.profiles,JSON.stringify(stats));
    function add(i) {
      if(col.reduce((sum,k)=>sum+pos(2-k),0)>requiredShortage+suffix[i]) return;
      if(col.reduce((sum,k)=>sum+pos(k-2),0)>maxExcess) return;
      if(i===t){ finishCut(delta,lambda); return; }
      const v=selected[i];
      const same=v!==1&&v!==kept+1&&types[v]===types[v-1];
      for(let m=same?row[v-1]:0;m<(1<<outside.length);++m) {
        if(pop[m]!==sizes[i]) continue;
        if(v<=kept && (m&((1<<lostHigh)-1))) continue;
        if(n===12 && lostHigh && v>kept && xy(v) && !(m&1)) continue;
        let canonical=true;
        for(const j of ids(m)) {
          if(col[j]>=2+maxExcess){ canonical=false; break; }
          for(let k=j<lostHigh?j:lostHigh;k<j;++k) if(prior[k]===prior[j]&&!(m&bit(k))) { canonical=false; break; }
          if(!canonical) break;
        }
        if(!canonical) continue;
        row[v]=m;
        graph[v]=(v<=kept?1:0)|(m<<(t+1));
        for(const j of ids(m)) { col[j]++; prior[j]|=bit(v); graph[outside[j]]|=bit(v); }
        add(i+1);
        for(const j of ids(m)) { col[j]--; prior[j]^=bit(v); graph[outside[j]]^=bit(v); }
      }
    }
    add(0);
  }

  function bOf(d,l) {return 10+d-l;}
  function profiles() {
    const choices=[];
    for(let d=0;d<=deficitLimit;++d) for(let l=0;l<=lossLimit+deficitLimit;++l) {
      const b=10+d-l, c=8-d;
      if(!domains[b-c]?.includes(c)) continue;
      choices.push({d,l});
    }
    for(let j=0;j<lostHigh;++j) graph[outside[j]]=1;
    function step(i,delta,lambda) {
      if(i===t){ cut(delta,lambda); return; }
      const v=selected[i];
      const first=i===0||i===kept ? 0 : types[v-1];
      for(let j=first;j<choices.length;++j) {
        const {d,l}=choices[j];
        if(delta+d>deficitLimit||lambda+l>lossLimit+deficitLimit) continue;
        const hh=2+2*d-l;
        const atOld=v<=kept;
        if(atOld && (d===0 || 10+d-l>10 || bOf(d,l)+8-d>16)) continue;
        const available=outside.length-(atOld ? lostHigh : 0);
        if(hh<(atOld?1:0)||hh-(atOld?1:0)>available) continue;
        types[v]=j; c[v]=8-d; h[v]=hh;
        step(i+1,delta+d,lambda+l);
      }
    }
    step(0,0,0);
  }
  profiles();
  console.log(JSON.stringify({scope,stats,examples}));
  const recorded = [
    stats.profiles, stats.cuts, stats.completions, stats.pretyped,
    stats.typed, stats.probe, stats.coverage, stats.minimumCover,
  ];
  assert.deepEqual(recorded, expected[scope]);
}
const selectedScopes = process.argv.slice(2);
for (const scope of selectedScopes.length ? selectedScopes : Object.keys(expected)) {
  assert.ok(Object.hasOwn(expected, scope), `Unknown scope ${scope}`);
  replay(scope);
}
