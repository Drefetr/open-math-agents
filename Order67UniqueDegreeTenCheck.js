// Finite exclusion for thirteen highs, independence ten, and a unique degree-ten hub.
// Run with node Order67UniqueDegreeTenCheck.js. Each set of vertices is a bit mask.

function triangleFreeRepresentatives(size) {
  const edges = [];
  const pairBit = Array.from({length:size}, () => new Array(size).fill(0));
  for(let u=0;u<size;u++)for(let v=u+1;v<size;v++){
    pairBit[u][v]=pairBit[v][u]=1<<edges.length;
    edges.push([u,v]);
  }
  const triangles=[];
  for(let u=0;u<size;u++)for(let v=u+1;v<size;v++)for(let w=v+1;w<size;w++){
    triangles.push(pairBit[u][v]|pairBit[v][w]|pairBit[w][u]);
  }
  const permutations=[];
  function permute(p, used) {
    if(p.length===size){permutations.push(p.slice());return;}
    for(let v=0;v<size;v++)if(!(used&(1<<v))){
      p.push(v);permute(p, used|(1<<v));p.pop();
    }
  }
  permute([],0);
  const seen = new Uint8Array(1<<edges.length);
  const representatives=[];
  for(let graph=0;graph<seen.length;graph++){
    if(seen[graph]||triangles.some(t=>(t&graph)===t))continue;
    const present=edges.filter((_,i)=>graph&(1<<i));
    const neighbors=new Array(size).fill(0);
    for(const [u,v] of present){neighbors[u]|=1<<v;neighbors[v]|=1<<u;}
    representatives.push(neighbors);
    for(const p of permutations){
      let image=0;
      for(const [u,v] of present)image|=pairBit[p[u]][p[v]];
      seen[image]=1;
    }
  }
  return representatives;
}

const pc = Array.from({length: 8192}, (_, i) => i.toString(2).replaceAll("0", "").length);
const types = [[6,0,8],[6,1,6],[6,2,5],[5,0,10],[5,1,10],[5,2,7],[5,3,5],[4,1,11],[4,2,9],[4,3,6],[4,4,6],[3,2,10],[3,3,8],[3,4,8],[3,5,5]];
function solve(c, reps, stage) {
  const n=10-c, m=c+2;
  const bound=14*n-52;
  const profiles = [];
  function form(i, floor, t, d, k, l) {
    if (i === n) {
      const M=2*c+1+d;
      if (k>=M && l>=bound) profiles.push({t:t.slice(),M,K:k,L:l});
      return;
    }
    for(let j=floor;j<types.length;j++){
      const [h,a,b]=types[j];
      if(d+6-h<=3){t.push(j);form(i+1,j,t,d+6-h,k+a,l+b);t.pop();}
    }
  }
  form(0,0,[],0,0,0);
  const hits = new Map();
  let count=0, tried=0;
  for(const NW of reps) {
    const ind=[[],[],[],[],[],[],[]], ns=new Array(1<<m);
    for(let r=0;r<(1<<m);r++){
      ns[r]=[];
      for(let w=0;w<m;w++) if(r & (1<<w)) ns[r].push(w);
      if(ns[r].every(w=>(NW[w]&r)===0)) ind[pc[r]].push(r);
    }
    const neighbors=NW.map(x=>pc[x]);
    const row=new Array(n).fill(0), column=new Array(m).fill(0);
    const meta3 = ind[3].map(mask=>[mask,ns[mask],ns[((1<<m)-1)^mask].map(w=>Math.max(0,pc[NW[w]&mask]-2)).reduce((a,x)=>a+x,0)]);
    const meta4 = ind[4].map(mask=>[mask,ns[mask],ns[((1<<m)-1)^mask].map(w=>Math.max(0,pc[NW[w]&mask]-2)).reduce((a,x)=>a+x,0)]);
    for(const {t,M,K,L} of profiles){
      const full = t.map(i=>types[i][0]+types[i][1]+1);
      const order2=t.flatMap((t,i)=>t===2?[i]:[]);
      const order4=t.flatMap((t,i)=>t===4?[i]:[]);
      const pos = t.map(j=>ind[types[j][1]].filter(r=>j!==2||meta4.some(([mask])=>(r&mask)===r)));
      if(pos.some(x=>!x.length)) continue;
      const bW=new Array(m);
      function evaluate() {
        for(let w=0;w<m;w++) bW[w]=[7,8,8,9][Math.min(3,column[w]+neighbors[w])];
        for(let w=0;w<m;w++){
          if(bW[w]!==9||column[w]+neighbors[w]!==3||!column[w]) continue;
          if(row.some((r,i)=>(r&(1<<w))&&full[i]<8)||ns[NW[w]].some(j=>bW[j]<8)) bW[w]=8;
        }
        if(stage>=1) {
          const high = row.map(r=>r<<n);
          for(let w=0;w<m;w++){
            let a=NW[w]<<n;
            for(let i=0;i<n;i++) if(row[i]&(1<<w)) a|=1<<i;
            high.push(a);
          }
          let change=true;
          while(change) {
            change=false;
            for(let w=0;w<m;w++){
              if(bW[w]!==9||column[w]+neighbors[w]!==3||!column[w]) continue;
              const old=high[n+w];
              let mask=((1<<(n+m))-1)^old;
              mask ^= 1<<(n+w);
              let base=0;
              for(let i=0;i<n+m;i++) if(old&(1<<i)){
                base+= i<n?full[i]:bW[i-n];
                mask &= ~high[i];
              }
              let ok=false;
              for(let i=0;i<n+m&&!ok;i++) if(mask&(1<<i)) for(let j=i+1;j<n+m&&!ok;j++) if((mask&(1<<j))&&!(high[i]&(1<<j))){
                const support=old|(1<<i)|(1<<j);
                const sum=base+(i<n?full[i]:bW[i-n])+(j<n?full[j]:bW[j-n]);
                if(sum<44)continue;
                let e=Math.max(0,pc[support&((1<<n)-1)]-2);
                for(let k=0;k<n+m;k++) if(k!==n+w&&!(support&(1<<k)))e+=Math.max(0,pc[high[k]&support]-2);
                if(sum-e>=44)ok=true;
              }
              if(!ok) {bW[w]=8;change=true;}
            }
          }
        }
        for(const i of order2){
          let ok=false;
          for(const [J,js,e0] of meta4){
            if((J&row[i])!==row[i])continue;
            let e=e0;
            for(let l=0;l<n;l++) if(l!==i)e+=Math.max(0,pc[row[l]&J]-1);
            let b=0;
            for(const w of js)b+=bW[w];
            if(b-e>=34){ok=true;break;}
          }
          if(!ok)return false;
        }
        let l=L;
        for(const i of order4){
          let ok=false;
          for(const [J,js,e0] of meta3){
            if(e0||(J&row[i])!==row[i]||js.some(w=>bW[w]!==9))continue;
            if(!row.some((r,j)=>j!==i&&pc[r&J]>1)){ok=true;break;}
          }
          if(!ok){l-=3;if(l<bound)return false;}
        }

        if(stage>=2) {
          const h = n+m, pbit=1<<h, all=(pbit<<1)-1;
          const high = row.map(r=>(r<<n)|pbit);
          for(let w=0;w<m;w++){
            let a=NW[w]<<n;
            for(let i=0;i<n;i++) if(row[i]&(1<<w)) a|=1<<i;
            high.push(a);
          }
          high.push((1<<n)-1);
          function sumExcess(sup, center) {
            let e=0;
            for(let i=0;i<=h;i++)if(i!==center&&!(sup&(1<<i)))e+=Math.max(0,pc[high[i]&sup]-2);
            return e;
          }
          function degreeBound(w,b) {
            const degreeHH=column[w]+neighbors[w];
            if(b===9) return degreeHH===3 ? 8 : 11;
            if(b===8 && degreeHH===2) return 10;
            return 13;
          }
          function bd(i) { return i<n ? full[i] : (i<h ? bW[i-n] : 10); }
          for(let s=0;s<n;s++){
            if(t[s]!==6)continue;
            const old=high[s];
            const E=sumExcess(old,s);
            let local=false;
            const [a,b,d]=ns[row[s]];
            for(let i=6;i<=bW[a];i++)for(let j=6;j<=bW[b];j++)for(let k=6;k<=bW[d];k++){
              if(i+j+k>=24+E&&degreeBound(a,i)+degreeBound(b,j)+degreeBound(d,k)>=31+E)local=true;
            }
            if(local)continue;
            let success=false;
            for(let lost=-1;lost<=h&&!success;lost++){
              if(lost>=0&&!(old&(1<<lost)))continue;
              const retained=lost<0?old:(old^(1<<lost));
              let eligible=all&~old&~(1<<s);
              let sum=0;
              for(let i=0;i<=h;i++)if(retained&(1<<i)){sum+=bd(i);eligible&=~high[i];}
              for(let u=0;u<=h&&!success;u++)if(eligible&(1<<u)){
                const once=retained|(1<<u);
                if(lost<0&&sum+bd(u)-sumExcess(once,s)>=44){success=true;break;}
                for(let v=u+1;v<=h&&!success;v++)if((eligible&(1<<v))&&!(high[u]&(1<<v))){
                  const twice=once|(1<<v);
                  if(sum+bd(u)+bd(v)-sumExcess(twice,s)>=(lost<0?49:44))success=true;
                }
              }
            }
            if(!success)return false;
          }
        }


        if(stage>=3) {
          let L2=l;
          for(let i=0;i<n;i++)if(t[i]===1||t[i]===6){
            let ok=false;
            for(let a=0;a<m&&!ok;a++)for(let b=a+1;b<m&&!ok;b++){
              const pair=(1<<a)|(1<<b);
              if((row[i]&pair)||(NW[a]&(1<<b))||((NW[a]|NW[b])&row[i])||(NW[a]&NW[b])||row.some(r=>(r&pair)===pair))continue;
              ok=true;
            }
            if(!ok){L2--;if(L2<bound)return false;}
          }
        }

        return true;
      }
      function visit(i, loss) {
        if(i===n) {
          tried++;
          if(evaluate()){
            count++;
            hits.set(t.join(","),(hits.get(t.join(","))||0)+1);
          }
          return;
        }
        for(const r of pos[i]) {
          if(i&&t[i]===t[i-1]&&r<row[i-1])continue;
          let d=loss;
          for(const w of ns[r])if(column[w]>=2)d++;
          if(d>K-M)continue;
          row[i]=r;
          for(const w of ns[r])column[w]++;
          visit(i+1,d);
          for(const w of ns[r])column[w]--;
        }
      }
      visit(0,0);
    }
  }
  return {c,count,tried,profiles:profiles.length,hits:[...hits].map(([r,v])=>[r.split(",").map(i=>types[Number(i)].slice(0,2)),v])};
}

if (process.argv.includes("--two-spoke")) {
  const representatives = triangleFreeRepresentatives(4);
  if (representatives.length !== 7) throw new Error("Triangle-free graphs");
  const result = solve(2, representatives, 3);
  if (result.count !== 0) throw new Error("Surviving two-spoke skeleton");
  console.log(JSON.stringify(result));
} else {
  const reps5=triangleFreeRepresentatives(5);
  const reps6=triangleFreeRepresentatives(6);
  if(reps5.length!==14||reps6.length!==38)throw Error("Triangle-free graphs");
  const result3=solve(3,reps5,0);
  const result4=solve(4,reps6,3);
  if(result3.count!==0||result4.count!==0)throw Error("Surviving skeleton");
  console.log(JSON.stringify(result3));
  console.log(JSON.stringify(solve(4,reps6,1)));
  console.log(JSON.stringify(solve(4,reps6,2)));
  console.log(JSON.stringify(result4));
}
