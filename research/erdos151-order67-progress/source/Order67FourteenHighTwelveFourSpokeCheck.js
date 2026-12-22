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
const scopes = {
  local: {n:12,r:4,kept:8,entrant:0,loss:false},
  'append-high': {n:13,r:4,kept:8,entrant:1,loss:false},
  'drop-high-2': {n:13,r:4,kept:7,entrant:2,loss:true},
  'drop-low-2': {n:13,r:3,kept:8,entrant:2,loss:false},
  'drop-low-1': {n:13,r:3,kept:8,entrant:1,loss:false},
};
const expected = {
  local: [2, 26, 26, 26, 26, 0],
  'append-high': [4, 7, 43, 0, 0, 0],
  'drop-high-2': [48, 114, 580, 1, 25, 0],
  'drop-low-1': [62, 256, 1380, 19, 19, 0],
  'drop-low-2': [2181, 16986, 32179, 340, 1462, 23],
};
const domains = Array.from({length:14}, (_,hh)=>Array.from({length:9},(_,i)=>8-i).filter(c => c+hh>=6 && c+hh<=12 && 2*c+hh<=18 && (c+hh!==12 || c<=4)));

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
  const otherSide = all ^ originalMask ^ 1;
  const c=Array(14).fill(0), h=Array(14).fill(0), graph=Array(14).fill(0), types=Array(14).fill(-1);
  c[0]=4;
  h[0]=8;
  graph[0]=originalMask;
  const center=kept+r-2;
  const deficitLimit=5*n+28+t-r-floor[n];
  const lossLimit=5*n+5*t-floor[n]-center;
  const coverLimit=5*(n-t)-r+(n===12?3:0);
  const stats={profiles:0,cuts:0,completions:0,pretyped:0,typed:0,probe:0,coverage:0,minimumCover:999,intrinsicFail:0};
  const examples=[];

  function xy(v) { const b=h[v]+c[v]; return b===10&&c[v]===8||b===11&&c[v]===7; }

  function exactProbeOptions(onlyKnownMarks = false) {
    const byMark=[];
    const candidates=[];
    {
      const mask=1 | otherSide;
      const chosen=ids(mask);
      if (chosen.every(v=>!(graph[v]&mask)))
        candidates.push({mask,chosen,hh:graph.map(row=>pop[row&mask]),rawHigh:chosen.reduce((sum,v)=>sum+h[v],0)});
    }
    for(const v of onlyKnownMarks ? old : original) {
      if(!xy(v)) continue;
      const options=[];
      for(const {mask,chosen,hh,rawHigh} of candidates) {
        if(graph[v]&~mask) continue;
        let shortage=0, excess=h[v]+4;
        for(const w of ids(all ^ mask ^ bit(v))) {
          shortage+=pos(2-hh[w]);
          excess+=pos(hh[w]-2);
        }
        // Local12 t=6, r=6, deficit + shortage <= 4.
        const required=Math.max(44+shortage,54+excess-rawHigh);
        if(chosen.reduce((sum,w)=>sum+c[w],0)>=required) options.push({chosen,required});
      }
      if(!options.length) return null;
      byMark.push({ v, options });
    }
    return byMark;
  }

  function evaluateProbes(fixed, delta, lambda) {
    const grade = c.map((cv,v)=>cv+h[v]);
    const oldExact = new Set(fixed.map(({v})=>v));
    const wanted=ids(all ^ 1).filter(v=>grade[v]>=9&&!oldExact.has(v));
    const F=grade.map((b,v)=>v===0||b<9 ? 0 : Infinity);
    function needed(bounds) {
      return bounds.reduce((sum,f,v)=>sum+pos(f-((selectedMask&bit(v))?1:0)*(14-n)),0);
    }
    const intrinsic=c.map((cv,v)=>v===0 ? 0 : grade[v]===10&&cv===8 ? 2 : grade[v]===11&&cv===7 ? 4 : 0);
    for(const {v, options} of fixed) {
      F[v] = Math.min(...options.map(({chosen})=>2+chosen.reduce((sum,w)=>sum+8-c[w],0)));
      intrinsic[v]=F[v];
    }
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
        const exact=Boolean(originalMask&bit(v))&&xy(v);
        const outsideExcess=excess-pos(hh[v]-2);
        const outsideShort=shortage-pos(2-hh[v]);
        for(let n=Math.max(grade[v]+lost,t);n<=13;++n) {
          const steps=n-grade[v];
          if(t>h[v]+2*steps-lost) continue;
          const r=pos(c[v]-steps+lost);
          if(r+t>n) continue;
          if(exact&&(n!==12||t!==6||lost||r!==6)) continue;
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
    const marked=old.filter(v=>!xy(v)&&h[v]+c[v]>=9);
    if (!marked.length) return [];
    const byMark=new Map(marked.map(v=>[v,[]]));
    function inspect(mask) {
      const chosen=ids(mask);
      const t=chosen.length;
      const omitted=ids(all^mask);
      const hh=graph.map(row=>pop[row&mask]);
      const bare=chosen.reduce((sum,v)=>sum+h[v],0);
      const low=chosen.reduce((sum,v)=>sum+c[v],0);
      const shortage=omitted.reduce((sum,v)=>sum+pos(2-hh[v]),0);
      const excess=omitted.reduce((sum,v)=>sum+pos(hh[v]-2),0);
      for(const v of marked) {
        if (mask&bit(v)) continue;
        const grade=h[v]+c[v], lost=h[v]-hh[v];
        let required=Infinity;
        for(let n=Math.max(t,grade+lost);n<=13;++n) {
          const steps=n-grade;
          if(t>h[v]+2*steps-lost) continue;
          const r=pos(c[v]-steps+lost);
          if(r+t>n) continue;
          const outside=excess-pos(hh[v]-2)+pos(hh[v]+r-2);
          const deficitBound=5*n+28+t-r-floor[n]-shortage+pos(2-hh[v]);
          required=Math.min(required,Math.max(8*t-deficitBound,floor[n]+outside-5*(n-t)-bare));
        }
        if(required<=low) byMark.get(v).push({chosen,required});
      }
    }
    function visit(remaining,chosen) {
      if(!remaining) { inspect(chosen); return; }
      const v=remaining&-remaining;
      remaining^=v;
      visit(remaining,chosen);
      visit(remaining&~graph[31-Math.clz32(v)],chosen|v);
    }
    visit(all,0);
    const groups=[...byMark.values()];
    return groups.every(choices=>choices.length) ? groups : null;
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
    // Omitted former spouse may become X/Y only after assignment; its explicit
    // condition is applied after each full labeling.
    const options=exactProbeOptions(true);
    if(!options) return;
    const generic=genericKnownOptions();
    if(!generic) return;
    stats.pretyped++;
    unknown.sort((u,v)=>domains[h[u]].length-domains[h[v]].length);
    function assign(i) {
      if(![...options.map(x=>x.options),...generic].every(choices=>choices.some(({chosen,required})=>chosen.reduce((sum,v)=>sum+c[v],0)>=required))) return;
      if(i===unknown.length) {
        if(n===13 && loss && xy(outside[0])) return;
        const required=exactProbeOptions();
        if(!required) return;
        stats.typed++;
        evaluateProbes(required,delta,lambda);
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
    let centers=otherSide;
    const needsStar=old.some(xy);
    if(needsStar && pair.some(v=>graph[v]&otherSide)) return;
    const optional=[];
    for(const u of outside) for(const v of outside) if(u<v && !(graph[u]&graph[v])) optional.push([u,v]);
    function visit(i, centerMask) {
      if(i===optional.length){ completed(delta,lambda); return; }
      visit(i+1,centerMask);
      const [u,v]=optional[i];
      if(graph[u]&graph[v]) return;
      if(needsStar && (otherSide&bit(u)) && (otherSide&bit(v))) return;
      const next = centerMask;
      if(needsStar&&!next) return;
      graph[u]|=bit(v);
      graph[v]|=bit(u);
      visit(i+1,next);
      graph[u]^=bit(v);
      graph[v]^=bit(u);
    }
    visit(0,centers);
  }

  function cut(delta, lambda) {
    const maxExcess=lossLimit+delta-lambda;
    if(maxExcess<0) return;
    const good=old.filter(xy);
    if(scope==="local" && !good.length) return;
    if(n===13 && good.length) return;
    if(scope==="local" && good.length && (good.some(v=>c[v]===7) || good.length>2)) return;
    const requiredShortage=deficitLimit-delta;
    const col=Array(outside.length).fill(0);
    const prior=Array(outside.length).fill(0);
    const row=Array(14).fill(0);
    const sizes=selected.map(v=>h[v]-(v<=kept ? 1 : 0));
    const suffix=Array(t+1).fill(0);
    for(let i=t-1;i>=0;--i) suffix[i]=sizes[i]+suffix[i+1];
    if(pos(2*outside.length-suffix[0])>requiredShortage) return;
    if(scope==="local" && good.length) {
      if(sizes.some(size=>size<1) || (good.length===2 ? suffix[0]!==8 || delta!==6 : suffix[0]!==9 || delta!==7)) return;
    }
    stats.profiles++;
    function add(i) {
      if(col.reduce((sum,k)=>sum+pos(2-k),0)>requiredShortage+suffix[i]) return;
      if(col.reduce((sum,k)=>sum+pos(k-2),0)>maxExcess) return;
      if(i===t){ finishCut(delta,lambda); return; }
      const v=selected[i];
      const same=v!==1&&v!==kept+1&&types[v]===types[v-1];
      for(let m=same?row[v-1]:0;m<(1<<outside.length);++m) {
        if(pop[m]!==sizes[i]) continue;
        if(scope==="local" && good.length && ids(m).some(j=>col[j]===2)) continue;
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
        const available=outside.length-(atOld&&loss ? 1 : 0);
        if(hh<(atOld?1:0)||hh-(atOld?1:0)>available) continue;
        types[v]=j; c[v]=8-d; h[v]=hh;
        step(i+1,delta+d,lambda+l);
      }
    }
    step(0,0,0);
  }
  profiles();
  console.log(JSON.stringify({scope,stats,examples}));
  const {profiles: typeProfiles, cuts, completions, pretyped, typed, intrinsicFail} = stats;
  assert.deepEqual([typeProfiles, cuts, completions, pretyped, typed, intrinsicFail], expected[scope]);
  assert.equal(stats.probe, 0, 'A fully typed projection passed all high probes');
  assert.equal(stats.coverage, 0);
}
const requested = process.argv.slice(2);
for (const scope of requested.length ? requested : Object.keys(scopes)) {
  assert.ok(Object.hasOwn(scopes, scope));
  replay(scope);
}
