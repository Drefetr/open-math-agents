// Test all candidate exact low-slot overflow groups of the isolated seven-spoke high.
const fs=require('node:fs');
const all=(1<<14)-1,v=7;
const bits=[[]], pop=new Uint8Array(all+1);
for(let m=1;m<=all;m++){const bit=m&-m;bits.push([31-Math.clz32(bit),...bits[m^bit]]);pop[m]=pop[m^bit]+1;}
const report={input:0, r5AllGood:0, r6None:0, r4AtMostOneBad:0, badPairs:0, doubleOverflow:0, survives:0};
const residues=[];
for(const path of process.argv.slice(2)){
 const d=fs.readFileSync(path);
 const {skipped}=JSON.parse(d.toString(d[0]===255?'utf16le':'utf8').trim());
 for(const {adj,upper,profile} of skipped){
   if(adj[v]!==0 || upper.some((b,i)=>b===10&&i!==0)) throw Error('Unexpected unclassified input.');
   report.input++;
   const h=adj.map(m=>pop[m]);
   if(upper.some((b,i)=>b===9 && h[i]>4)) throw Error('Uncovered grade-nine low-bad type.');
   const lowGood=(i,b)=>b===10||b===9&&b-h[i]>=5;
   const independent=mask=>bits[mask].every(i=>!(adj[i]&mask));
   const base=upper.map((b,i)=>i<=7?b:Math.max(6,h[i]));
   const rawMasks=[];
   for(let m=0;m<=all;m++)if(!(m&1<<v)&&pop[m]===4&&independent(m)) rawMasks.push(m);
   function excess(mark,support){
     let plus=0, minus=0;
     for(const i of bits[all ^ (support|1<<mark)]){
       const k=pop[adj[i]&support];
       plus+=Math.max(0,k-2);minus+=Math.max(0,2-k);
     }
     return [plus,minus];
   }
   function terminalFits(mask,r,b){
     const selected=bits[mask], [E,shortage]=excess(v,mask);
     return 30+selected.reduce((sum,i)=>sum+b[i],0)-(r-2)-E>=63 &&
       r+shortage+selected.reduce((sum,i)=>sum+7+h[i]-b[i],0)<=15;
   }
   let r5Bad=false,r4TooManyBad=false;
   for(const m of rawMasks){
     const nodes=bits[m];
     if(!terminalFits(m,4,upper))continue;
     const b=[...upper];
     function assign(pos){
       if(!terminalFits(m,4,b))return;
       if(pos===nodes.length){
         const bad=nodes.filter(i=>!lowGood(i,b[i])).length;
         if(bad>1)r4TooManyBad=true;
         if(bad>0&&terminalFits(m,5,b))r5Bad=true;
         return;
       }
       const i=nodes[pos];
       for(let grade=upper[i];grade>=base[i];grade--){
         b[i]=grade;assign(pos+1);
       }
       b[i]=upper[i];
     }
     assign(0);
   }
   const r6=rawMasks.some(m=>terminalFits(m,6,upper));
   if(r5Bad||r4TooManyBad||r6)throw Error('Missing low-slot profile hypothesis.');
   report.r5AllGood++;report.r6None++;report.r4AtMostOneBad++;

   const good=upper.flatMap((b,i)=>i!==v&&lowGood(i,b)?[i]:[]);
   const bad=upper.flatMap((b,i)=>i!==v&&base[i]<=Math.min(8,b)?[i]:[]);
   const groups=[];
   for(const x of good)for(const y of bad)for(const z of bad){
     if(y>=z||x===y||x===z)continue;
     const group=1<<x|1<<y|1<<z;
     if(!independent(group)||adj[y]&adj[z])continue;
     const bounds=[...upper];
     bounds[y]=Math.min(bounds[y],8);bounds[z]=Math.min(bounds[z],8);
     if([y,z].every((i,k)=>rawMasks.some(m=>m&1<<x&&m&1<<i&&!(m&1<<[z,y][k])&&terminalFits(m,4,bounds))))
       groups.push({x,y,z,group});
   }
   report.badPairs+=groups.length;
   function fits(mark,support,n,r,centered,b){
     const nodes=bits[support],[E,shortage]=excess(mark,support);
     const floor=n===9?52:63;
     return 5*(n-nodes.length)+nodes.reduce((sum,i)=>sum+b[i],0)-centered-E>=floor &&
       5*n+28-r-shortage-nodes.reduce((sum,i)=>sum+7+h[i]-b[i],0)>=floor;
   }
   function permits(mark,b){
     const grade=b[mark], low=grade-h[mark], old=adj[mark];
     if(grade===10)return fits(mark,old,10,low,8,b);
     if(grade!==9)return true;
     if(fits(mark,old,9,low,7,b))return true;
     const candidates=bits[all ^ (old|1<<mark)];
     function tryAdd(kept,r,E,max){
       if(fits(mark,kept,10,r,E,b))return true;
       const previous=[];
       for(const i of candidates){
         if(adj[i]&kept)continue;
         const next=kept|1<<i;
         if(fits(mark,next,10,r,E,b))return true;
         if(max===2&&previous.some(j=>!(adj[i]&1<<j)&&fits(mark,next|1<<j,10,r,E,b)))return true;
         previous.push(i);
       }
       return false;
     }
     if(tryAdd(old,low,7,1))return true;
     if(low>0&&tryAdd(old,low-1,6,2))return true;
     return bits[old].some(i=>tryAdd(old^1<<i,low,6,2));
   }
   let survivor=false;
   for(const a of groups)for(const b of groups){
     if(a.group&b.group||a.group>=b.group)continue;
     report.doubleOverflow++;
     const bounds=[...upper];
     for(const i of [a.y,a.z,b.y,b.z])bounds[i]=Math.min(bounds[i],8);
     const required=[0,1,2,3,4,5,6,a.x,b.x];
     if(required.some(i=>!permits(i,bounds)))continue;
     if([a,b].some(({x,y,z})=>![y,z].every((i,j)=>rawMasks.some(m=>
       m&1<<x&&m&1<<i&&!(m&1<<[z,y][j])&&terminalFits(m,4,bounds)))))continue;
     survivor=true;
     if(residues.length<20)residues.push({adj,upper,profile,a,b});
   }
   if(survivor)report.survives++;
 }
}
console.log(JSON.stringify({report,residues}));
