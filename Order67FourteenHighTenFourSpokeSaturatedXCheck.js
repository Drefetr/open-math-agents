// Necessary ordinary-high completions of zero-deficit stars with two or three X.
const fs=require('node:fs');
const raw=fs.readFileSync(process.argv[2]);
const text=raw.toString(raw[0]===255?'utf16le':'utf8').trim();
const {examples,counter}=JSON.parse(text.slice(text.indexOf('{')));
if(examples.length!==counter.survivors)throw Error('Supply the complete --dump.');
const ALL=(1<<14)-1;
const members=[[]], pop=new Uint8Array(1<<14);
for(let m=1;m<=ALL;m++){const bit=m&-m;members.push([31-Math.clz32(bit),...members[m^bit]]);pop[m]=pop[m^bit]+1;}
const bits=m=>members[m];
const stats={applicable:0,unchecked:0,completeExtraPairs:0,highProbePass:0,shapesRemain:0};
const remains=[];
for(const {adj,upper,profile,rows} of examples){
  const x=profile.flatMap(([b,c],j)=>b===8&&c===6?[j+1]:[]);
  if(upper.some((b,i)=>i!==0&&b===10)||x.length<2||!profile.every(([b,c])=>c===6&&b>=8)){
    stats.unchecked++;continue;
  }
  if(x.length>3)throw Error('Impossible raw profile.');
  stats.applicable++;
  const h=adj.map(mask=>pop[mask]), ord=[...adj], chosen=[];
  const knownT=profile.flatMap(([b,c],j)=>b===9&&c===6?[j+1]:[]);
  const bareCross=Array.from({length:7},(_,j)=>pop[adj[j+7]&adj[0]]);
  if(bareCross.some(d=>d>2))continue;
  const place=(i,j)=>{
    if(ord[i]&1<<j)return false;
    const common=ord[i]&ord[j];
    if(common&(adj[i]|adj[j]))return false;
    if(bits(common).some(k=>ord[k]&common))return false;
    ord[i]|=1<<j;ord[j]|=1<<i;return true;
  };
  const undo=(i,j)=>{ord[i]^=1<<j;ord[j]^=1<<i;};
  function permitsAll(){
    stats.completeExtraPairs++;
    const grades=[...upper];
    const exact=i=>i<=6;
    for(let i=7;i<14;i++){
      const e=pop[ord[i]^adj[i]];
      if((e>=3||e>=1&&h[i]===3)&&grades[i]===9)grades[i]=8;
      if(e>=3&&h[i]===2&&grades[i]===8)grades[i]=7;
      if(grades[i]<Math.max(6,h[i]))return;
    }
    function fits(mark,m,n,r,E,O){
      const support=bits(m), floor=n===9?52:63;
      let bare=5*(n-support.length)+support.reduce((sum,i)=>sum+grades[i],0);
      let defect=support.reduce((sum,i)=>sum+7+h[i]-grades[i],0);
      let excess=E;
      let ordinary=O+support.reduce((sum,i)=>sum+(i===0?4:knownT.includes(i)?5:x.includes(i)?3:0),0);
      for(const w of bits(ALL^(m|1<<mark))){
        const bare=pop[adj[w]&m], full=pop[ord[w]&m];
        excess+=Math.max(0,bare-2);defect+=Math.max(0,2-bare);ordinary+=Math.max(0,full-2);
      }
      return bare-excess>=floor && 5*n+28-r-defect>=floor && ordinary<=(n===9?19:36);
    }
    function nine(mark,m,r,E,O){
      if(fits(mark,m,9,r,E,O))return true;
      const candidates=bits(ALL^(m|1<<mark));
      function gain(kept,rNew,bare,ordinary,count){
        if(fits(mark,kept,10,rNew,bare,ordinary))return true;
        const prior=[];
        for(const u of candidates){
          if(ord[u]&kept)continue;
          const next=kept|1<<u;
          if(fits(mark,next,10,rNew,bare,ordinary))return true;
          if(count===2&&prior.some(v=>!(ord[u]&1<<v)&&fits(mark,next|1<<v,10,rNew,bare,ordinary)))return true;
          prior.push(u);
        }
        return false;
      }
      if(gain(m,r,E,O,1))return true;
      if(pop[m]<9&&gain(m,Math.max(0,r-1),E-1,O-1,2))return true;
      return bits(m).some(u=>gain(m^1<<u,r,E-1,O-1,2));
    }
    function fixed(){
      if(!fits(0,adj[0],10,4,8,8))return false;
      if(knownT.some(i=>!nine(i,adj[i],6,7,7)))return false;
      return chosen.every(([i,u,v])=>nine(i,adj[i]|1<<u,6,6,7)&&nine(i,adj[i]|1<<v,6,6,7));
    }
    if(!fixed())return;
    let changed=true;
    while(changed){
      changed=false;
      for(let i=7;i<14;i++) if(grades[i]===9&&!nine(i,adj[i],9-h[i],7,7)){
        grades[i]=8;
        if(grades[i]<h[i])return;
        changed=true;
      }
      if(changed&&!fixed())return;
    }
    stats.highProbePass++;
    return {ord:[...ord],grades,chosen:chosen.map(row=>[...row])};
  }
  const byRow=[];
  for(const i of x){
    const options=[];
    for(let u=7;u<14;u++)for(let v=u+1;v<14;v++){
      if(adj[i]&((1<<u)|(1<<v))||adj[i]&adj[u]||adj[i]&adj[v]||adj[u]&1<<v||adj[u]&adj[v])continue;
      options.push([i,u,v]);
    }
    byRow.push(options);
  }
  const survivors=[];
  for(const tripleAt of x.length===2?[-1]:[7,8,9,10,11,12,13]){
    const left=bareCross.map((d,i)=>2+Number(i+7===tripleAt)-d);
    function search(step){
      if(step===x.length){
        if(left.some(d=>d!==0))throw Error('Crossing mismatch.');
        const pass=permitsAll();
        if(pass)survivors.push(pass);
        return;
      }
      for(const [i,u,v] of byRow[step]){
        if(left[u-7]<=0||left[v-7]<=0||!place(i,u))continue;
        if(!place(i,v)){undo(i,u);continue;}
        let added=false;
        if(!(ord[u]&1<<v)){
          if(!place(u,v)){undo(i,v);undo(i,u);continue;}
          added=true;
        }
        left[u-7]--;left[v-7]--;chosen.push([i,u,v]);
        search(step+1);
        chosen.pop();left[u-7]++;left[v-7]++;
        if(added)undo(u,v);
        undo(i,v);undo(i,u);
      }
    }
    search(0);
  }
  if(survivors.length){
    stats.shapesRemain++;
    remains.push({adj,upper,profile,rows,survivors});
  }
}
console.log(JSON.stringify({stats,remains}));
