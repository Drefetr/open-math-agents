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
const argument = Number(process.argv[2]);
assert.ok([1, 2, 3].includes(argument), "Pass the marked low degree: 1, 2 or 3.");
const spokes = argument;
const oldCount = 12 - spokes;
const scopes = {
  'append-high': {n: 13, r: spokes, kept: oldCount, entrant: 1, loss: false},
  'append-low': {n: 13, r: spokes, kept: oldCount, entrant: 0, loss: false},
  'drop-high-2': {n: 13, r: spokes, kept: oldCount - 1, entrant: 2, loss: true},
  'drop-high-1': {n: 13, r: spokes, kept: oldCount - 1, entrant: 1, loss: true},
  'drop-high-0': {n: 13, r: spokes, kept: oldCount - 1, entrant: 0, loss: true},
  'drop-low-2': {n: 13, r: spokes - 1, kept: oldCount, entrant: 2, loss: false},
  'drop-low-1': {n: 13, r: spokes - 1, kept: oldCount, entrant: 1, loss: false},
  'drop-low-0': {n: 13, r: spokes - 1, kept: oldCount, entrant: 0, loss: false},
};
// For c=3 the high-to-two-lows swap fails the initial loss budget.
if (spokes === 3) delete scopes['drop-high-0'];
const domains = Array.from({length: 14}, (_, h) =>
  Array.from({length: 9}, (_, i) => 8 - i).filter((c) =>
    c + h >= 6 && c + h <= 12 && 2 * c + h <= 18 && (c + h !== 12 || c <= spokes)));

function replay(scope) {
  const {n,r,kept,entrant,loss} = scopes[scope];
  const t = kept+entrant;
  const outside = Array.from({length:13-t}, (_,i)=>t+1+i);
  const old = Array.from({length:kept},(_,i)=>i+1);
  const pair = Array.from({length:entrant},(_,i)=>kept+1+i);
  const original = loss ? [...old, outside[0]] : old;
  const selected = [...old, ...pair];
  const selectedMask = maskOf(selected);
  const originalMask = maskOf(original);
  const c=Array(14).fill(0), h=Array(14).fill(0), graph=Array(14).fill(0), types=Array(14).fill(-1);
  c[0]=spokes;
  h[0]=oldCount;
  graph[0]=originalMask;
  const center=kept+r-2;
  const deficitLimit=5*n+28+t-r-floor[n];
  const lossLimit=5*n+5*t-floor[n]-center;
  const coverLimit=5*(n-t)-r+(n===12?3:0);
  const stats={profiles:0,cuts:0,completions:0,pretyped:0,typed:0,probe:0,coverage:0,minimumCover:999,intrinsicFail:0};
  const examples=[];

  function xy(v) { const b=h[v]+c[v]; return b===10&&c[v]===8||b===11&&c[v]===7; }

  function evaluateProbes(delta, lambda) {
    const grade = c.map((cv,v)=>cv+h[v]);
    const wanted=ids(all ^ 1).filter(v=>grade[v]>=7);
    const F=grade.map((b,v)=>v===0||b<7 ? 0 : Infinity);
    function needed(bounds) {
      return bounds.reduce((sum,f,v)=>sum+pos(f-((selectedMask&bit(v))?1:0)*(14-n)),0);
    }
    const intrinsic=c.map((cv,v)=>v===0 ? 0 : grade[v]===10&&cv===8 ? 2 : grade[v]===11&&cv===7 ? 4 : 0);
    if(needed(intrinsic)>coverLimit){ stats.intrinsicFail++; return; }

    function inspect(mask) {
      const t=pop[mask];
      const chosen=ids(mask);
      const omitted=ids(all ^ mask);
      const deficit=chosen.reduce((sum,v)=>sum+8-c[v],0);
      const raw=chosen.reduce((sum,v)=>sum+grade[v],0);
      const hh=graph.map(row=>pop[row&mask]);
      const excess=omitted.reduce((sum,w)=>sum+pos(hh[w]-2),0);
      const shortage=omitted.reduce((sum,w)=>sum+pos(2-hh[w]),0);
      for(const v of wanted) {
        if(mask&bit(v)||F[v]===intrinsic[v]) continue;
        const lost=h[v]-hh[v];
        const outsideExcess=excess-pos(hh[v]-2);
        const outsideShort=shortage-pos(2-hh[v]);
        for(let n=Math.max(9,grade[v]+lost,t);n<=13;++n) {
          const steps=n-grade[v];
          if(t>h[v]+2*steps-lost) continue;
          const r=pos(c[v]-steps+lost);
          if(r+t>n) continue;
          if(raw+5*(n-t)-outsideExcess-pos(hh[v]+r-2)<floor[n]) continue;
          const budget=5*n+28+t-r-deficit-floor[n];
          if(outsideShort>budget) continue;
          F[v]=Math.min(F[v],pos(r-budget));
        }
      }
    }
    function visit(remaining, chosen) {
      if(!remaining){ inspect(chosen); return; }
      const next=remaining&-remaining;
      remaining^=next;
      visit(remaining,chosen);
      visit(remaining&~graph[31-Math.clz32(next)],chosen|next);
    }
    visit(all,0);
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
    const marked=old.filter(v=>h[v]+c[v]>=7);
    if (!marked.length) return [];
    const minimum=marked.map(()=>new Int16Array(1<<outside.length).fill(120));
    const cut=new Uint8Array(14);
    const maximumW=new Uint8Array(1<<outside.length);
    for(let mask=1;mask<maximumW.length;++mask) {
      const isolated=mask&-mask;
      maximumW[mask]=maximumW[mask^isolated]+c[outside[31-Math.clz32(isolated)]];
    }
    function inspect(mask) {
      const t=pop[mask];
      const outsideMask=mask>>(tRoot+1);
      let selected=mask, omitted=all^mask;
      let highSum=0, fixedC=0;
      while(selected) {
        const id=31-Math.clz32(selected&-selected);
        selected&=selected-1;
        highSum+=h[id];
        if(id<=tRoot) fixedC+=c[id];
      }
      let short=0, extra=0;
      while(omitted) {
        const id=31-Math.clz32(omitted&-omitted);
        omitted&=omitted-1;
        const count=pop[graph[id]&mask];
        cut[id]=count;
        if(count<2) short+=2-count;
        else extra+=count-2;
      }
      for(let i=0;i<marked.length;++i) {
        const v=marked[i];
        if(mask&bit(v)||minimum[i][0]<=0||minimum[i][outsideMask]<=0) continue;
        const grade=h[v]+c[v], lost=h[v]-cut[v];
        const offShort=short-pos(2-cut[v]);
        const offExtra=extra-pos(cut[v]-2);
        let required=minimum[i][outsideMask];
        for(let n=Math.max(9,t,grade+lost);n<=13;++n) {
          const moves=n-grade;
          if(t>h[v]+2*moves-lost) continue;
          const r=pos(c[v]-moves+lost);
          if(r+t>n) continue;
          const cap=5*n+28+t-r-floor[n]-offShort;
          const needRaw=floor[n]+offExtra+pos(cut[v]+r-2)-5*(n-t)-highSum;
          const need=Math.max(8*t-cap,needRaw)-fixedC;
          if(need<required && need<=maximumW[outsideMask]) required=need;
        }
        minimum[i][outsideMask]=required;
      }
    }
    const tRoot=t;
    function visit(remaining,chosen) {
      if(!remaining) { inspect(chosen); return; }
      const v=remaining&-remaining;
      remaining^=v;
      visit(remaining,chosen);
      visit(remaining&~graph[31-Math.clz32(v)],chosen|v);
    }
    visit(all,0);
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
    const generic=genericKnownOptions();
    if(!generic) return;
    stats.pretyped++;
    unknown.sort((u,v)=>domains[h[u]].length-domains[h[v]].length);
    function assign(i) {
      if(!generic.every(choices=>choices.some(({chosen,required})=>chosen.reduce((sum,v)=>sum+c[v],0)>=required))) return;
      if(i===unknown.length) {
        const gradeTwelve=maskOf(ids(all).filter(v=>h[v]+c[v]===12));
        const forbiddenAtGradeTwelve=gradeTwelve|maskOf(ids(all).filter(xy));
        if(ids(gradeTwelve).some(v=>graph[v]&forbiddenAtGradeTwelve)) return;
        stats.typed++;
        evaluateProbes(delta,lambda);
        return;
      }
      const w=unknown[i];
      for(const cw of domains[h[w]]) { c[w]=cw; assign(i+1); }
      c[w]=domains[h[w]][0];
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
    function add(i) {
      if(col.reduce((sum,k)=>sum+pos(2-k),0)>requiredShortage+suffix[i]) return;
      if(col.reduce((sum,k)=>sum+pos(k-2),0)>maxExcess) return;
      if(i===t){ finishCut(delta,lambda); return; }
      const v=selected[i];
      const same=v!==1&&v!==kept+1&&types[v]===types[v-1];
      for(let m=same?row[v-1]:0;m<(1<<outside.length);++m) {
        if(pop[m]!==sizes[i]) continue;
        if(loss&&v<=kept&&(m&1)) continue;
        if(loss&&v>kept&&xy(v)&&!(m&1)) continue;
        let canonical=true;
        for(const j of ids(m)) {
          if(col[j]>=2+maxExcess){ canonical=false; break; }
          for(let k=loss?1:0;k<j;++k) if(prior[k]===prior[j]&&!(m&bit(k))) { canonical=false; break; }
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

  function profiles() {
    const choices=[];
    for(let d=0;d<=deficitLimit;++d) for(let l=0;l<=lossLimit+deficitLimit;++l) {
      const b=10+d-l, c=8-d;
      if(!domains[b-c]?.includes(c)) continue;
      choices.push({d,l});
    }
    if(loss) graph[outside[0]]=1;
    function step(i,delta,lambda) {
      if(i===t){ cut(delta,lambda); return; }
      const v=selected[i];
      const first=i===0||i===kept ? 0 : types[v-1];
      for(let j=first;j<choices.length;++j) {
        const {d,l}=choices[j];
        if(delta+d>deficitLimit||lambda+l>lossLimit+deficitLimit) continue;
        const hh=2+2*d-l;
        const atOld=v<=kept;
        if(atOld && l===0) continue;
        const available=outside.length-(atOld&&loss ? 1 : 0);
        if(hh<(atOld?1:0)||hh-(atOld?1:0)>available) continue;
        types[v]=j; c[v]=8-d; h[v]=hh;
        step(i+1,delta+d,lambda+l);
      }
    }
    step(0,0,0);
  }
  profiles();
  console.log(JSON.stringify({spokes, scope, stats, examples}));
  assert.equal(stats.probe, 0, "A projection passed every marked high probe.");
  assert.equal(stats.coverage, 0);
}
const requested = process.argv.slice(3);
for (const scope of requested.length ? requested : Object.keys(scopes)) {
  assert.ok(Object.hasOwn(scopes, scope));
  replay(scope);
}
