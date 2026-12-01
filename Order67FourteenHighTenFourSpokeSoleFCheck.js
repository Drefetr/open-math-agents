// Degree-seven F at an eta=0 sole-D star. Test its complete small extra link.
const fs=require('node:fs');
const raw=fs.readFileSync(process.argv[2]);
const text=raw.toString(raw[0]===255?'utf16le':'utf8').trim();
const {examples,counter}=JSON.parse(text.slice(text.indexOf('{')));
if(examples.length!==counter.survivors)throw Error('Supply the complete --dump.');
const ALL=(1<<14)-1, wm=ALL ^ ((1<<7)-1);
const members=[[]], pop=new Uint8Array(1<<14);
for(let m=1;m<=ALL;m++){const bit=m&-m;members.push([31-Math.clz32(bit),...members[m^bit]]);pop[m]=pop[m^bit]+1;}
const bits=m=>members[m];
const stats={applicable:0,unchecked:0,extraTypes:0,highProbePass:0,linkPass:0,shapesRemain:0};
const remains=[];
for(const {adj,upper,profile,rows} of examples){
  const f=profile.findIndex(([b,c])=>b===7&&c===6)+1;
  const x=profile.findIndex(([b,c])=>b===8&&c===6)+1;
  if(!f||upper.some((b,i)=>i!==0&&b===10)){stats.unchecked++;continue;}
  if(!profile.every(([b,c])=>c===6&&b>=7))throw Error('Not an eta=0 F case.');
  stats.applicable++;
  const h=adj.map(mask=>pop[mask]), ord=[...adj];
  const knownT=profile.flatMap(([b,c],j)=>b===9&&c===6?[j+1]:[]);
  if(knownT.length!==5-Number(x>0))throw Error('Unexpected profile.');
  const place=(i,j)=>{
    if(ord[i]&1<<j)return false;
    const common=ord[i]&ord[j];
    if(common&(adj[i]|adj[j]))return false;
    if(bits(common).some(k=>ord[k]&common))return false;
    ord[i]|=1<<j;ord[j]|=1<<i;return true;
  };
  const undo=(i,j)=>{ord[i]^=1<<j;ord[j]^=1<<i;};
  const noObstruction=(i,j)=>i!==j&&!(adj[i]&1<<j)&&!(adj[i]&adj[j]);

  function growWorkspace(df, dx, offs) {
    const b=[...upper];
    for(let i=7;i<14;i++){
      const e=pop[ord[i]^adj[i]];
      if((e>=3||e>=1&&h[i]===3)&&b[i]===9)b[i]=8;
      if(e>=3&&h[i]===2&&b[i]===8)b[i]=7;
      if(b[i]<Math.max(6,h[i]))return null;
    }
    function fits(mark,m,n,r,E,O){
      const support=bits(m), floor=n===9?52:63;
      let bare=5*(n-support.length)+support.reduce((sum,i)=>sum+b[i],0);
      let defect=support.reduce((sum,i)=>sum+7+h[i]-b[i],0);
      let excess=E;
      let ordinary=O+support.reduce((sum,i)=>sum+(i===0?4:knownT.includes(i)?5:
        i===x?13-dx+Number(dx===8):i===f?13-df+Number(df===7):0),0);
      for(const j of bits(ALL^(m|1<<mark))){
        const bare=pop[adj[j]&m], full=pop[ord[j]&m];
        excess+=Math.max(0,bare-2);defect+=Math.max(0,2-bare);ordinary+=Math.max(0,full-2);
      }
      return bare-excess>=floor && 5*n+28-r-defect>=floor && ordinary<=(n===9?19:36);
    }
    function grow(mark,start,initial,r0){
      if(start>10)return false;
      const old=adj[mark], tested=new Set();
      function next(n,m,r){
        const key=(n*8+r)*(1<<14)+m;
        if(tested.has(key))return false;
        tested.add(key);
        const E=Math.max(0,r+pop[old&m]-2);
        const O=Math.max(0,r+pop[ord[mark]&m]-2,start-(n-start)-2);
        if(n>=9&&fits(mark,m,n,r,E,O))return true;
        if(n===10)return false;
        const candidates=bits(ALL^(m|1<<mark));
        function add(kept,r1,maximum){
          if(next(n+1,kept,r1))return true;
          const prior=[];
          for(const u of candidates){
            if(ord[u]&kept)continue;
            const support=kept|1<<u;
            if(next(n+1,support,r1))return true;
            if(maximum===2&&prior.some(v=>!(ord[u]&1<<v)&&next(n+1,support|1<<v,r1)))return true;
            prior.push(u);
          }
          return false;
        }
        if(add(m,r,1))return true;
        if(pop[m]<n&&add(m,Math.max(0,r-1),2))return true;
        return bits(m).some(i=>add(m^1<<i,r,2));
      }
      return next(start,initial,r0);
    }
    function fixed(){
      if(!fits(0,adj[0],10,4,8,8))return false;
      if(knownT.some(i=>!grow(i,9,adj[i],6)))return false;
      if(x && offs.some(i=>!grow(x,9,adj[x]|1<<i,6)))return false;
      if(x && !grow(x,8,adj[x],6))return false;
      return grow(f,7,adj[f],6);
    }
    if(!fixed())return null;
    let changed=true;
    while(changed){
      changed=false;
      for(let i=7;i<14;i++)if(b[i]===9&&!grow(i,9,adj[i],9-h[i])){
        b[i]=8;if(h[i]>8)return null;changed=true;
      }
      if(changed&&!fixed())return null;
    }
    return {b,grow};
  }

  const fOptions=bits(wm).filter(i=>noObstruction(f,i));
  const xOptions=[[]];
  if(x)for(let i=7;i<14;i++)for(let j=i+1;j<14;j++)
    if(noObstruction(x,i)&&noObstruction(x,j)&&noObstruction(i,j))xOptions.push([i,j]);
  const results=[];
  for(const xExtras of xOptions){
    const xAdded=[];
    if(xExtras.length){
      const [i,j]=xExtras;
      if(!place(x,i))continue;
      xAdded.push([x,i]);
      if(!place(x,j)){undo(x,i);continue;}
      xAdded.push([x,j]);
      if(!place(i,j)){undo(x,j);undo(x,i);continue;}
      xAdded.push([i,j]);
    }
    const dx=x?(xExtras.length?10:8):0;
    const xc0=x&&dx===10&&xExtras.every(i=>pop[ord[i]&adj[0]]===1)?0:Number(x&&dx===10);
    for(let subset=0;subset<1<<fOptions.length;subset++){
      const hs=bits(subset).map(i=>fOptions[i]);
      if(hs.length>6||hs.some((i,j)=>hs.slice(j+1).some(k=>adj[i]&1<<k)))continue;
      const fAdded=[];
      for(const i of hs){
        if(!place(f,i))break;
        fAdded.push(i);
      }
      if(fAdded.length===hs.length)for(let low=0;low<=2;low++){
        const e=hs.length+low, df=7+e;
        if(e===1||df>13)continue;
        const ordinaryExcess=8+bits(wm).reduce((sum,i)=>sum+Math.max(0,pop[ord[i]&adj[0]]-2),0);
        const fMissing=low===0&&e>0&&!hs.some((i,j)=>pop[ord[i]&adj[0]]===1&&
          hs.slice(j+1).some(k=>pop[ord[k]&adj[0]]===1&&noObstruction(i,k)))?1:0;
        const xMissing=x&&dx===10&&xExtras.some(i=>pop[ord[i]&adj[0]]>1)?1:xc0;
        const cost=5*knownT.length+13-df+Number(!e)+(x?13-dx+Number(dx===8):0)+fMissing+xMissing;
        if(cost+ordinaryExcess>36)continue;
        stats.extraTypes++;
        const link=Array(e).fill(0), edges=[];
        const vs=Array.from({length:e},(_,i)=>i);
        for(let i=0;i<e;i++)for(let j=i+1;j<e;j++){
          if(i>=hs.length||j>=hs.length) {
            // The two ordinary extra lows are necessarily adjacent.
            if(i>=hs.length&&j>=hs.length){link[i]|=1<<j;link[j]|=1<<i;}
            else edges.push([i,j,false]);
          }else if(ord[hs[i]]&1<<hs[j]){link[i]|=1<<j;link[j]|=1<<i;}
          else if(noObstruction(hs[i],hs[j]))edges.push([i,j,true]);
        }
        if(vs.some(i=>pop[link[i]]&&bits(link[i]).some(j=>link[i]&link[j])))continue;
        function complete(k){
          if(k===edges.length){
            if(link.some(d=>!d))return;
            const probes=growWorkspace(df,dx,xExtras);
            if(!probes)return;
            stats.highProbePass++;
            for(let mask=1;mask<1<<e;mask++){
              const g=bits(mask);
              if(g.length>3||g.some(i=>link[i]&mask))continue;
              const high=g.filter(i=>i<hs.length).reduce((sum,i)=>sum|1<<hs[i],0);
              if(!probes.grow(f,7+g.length,adj[f]|high,6))return;
            }
            stats.linkPass++;
            results.push({ord:[...ord],grades:probes.b,hs:[...hs],ell:6+low,dx,df,xExtras:[...xExtras]});
            return;
          }
          complete(k+1);
          const [i,j,isHigh]=edges[k];
          if(link[i]&link[j])return;
          if(isHigh&&!place(hs[i],hs[j]))return;
          link[i]|=1<<j;link[j]|=1<<i;
          complete(k+1);
          link[i]^=1<<j;link[j]^=1<<i;
          if(isHigh)undo(hs[i],hs[j]);
        }
        complete(0);
      }
      for(const i of fAdded)undo(f,i);
    }
    for(const [i,j] of xAdded.reverse())undo(i,j);
  }
  if(results.length){
    stats.shapesRemain++;
    remains.push({adj,upper,profile,rows,results});
  }
}
console.log(JSON.stringify({stats,remains}));
