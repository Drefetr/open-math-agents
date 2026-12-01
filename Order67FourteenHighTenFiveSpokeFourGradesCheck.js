// Exact grading and necessary ordinary growth probes on surviving bare high graphs.
const fs = require('node:fs');
const buffer = fs.readFileSync(process.argv[2]);
const content = buffer.toString(buffer[0]===255 ? 'utf16le' : 'utf8').replace(/^\uFEFF/, '').trim();
const cases = content.split(/\r?\n/).filter(Boolean).map(JSON.parse);
const ALL = (1 << 14) - 1;
const ct = new Uint8Array(ALL + 1), ids = [[]];
for (let m=1;m<=ALL;m++) {
  const bit=m&-m;
  ct[m]=ct[m^bit]+1;
  ids.push([31-Math.clz32(bit),...ids[m^bit]]);
}
const pop = m => ct[m];
const bits = m => ids[m];
const rows = [];

for (const {name,stats:initial,survivors} of cases) {
  if (survivors.length !== initial.passes) throw Error('Use the complete --dump high graph output.');
  const stats={graphs:survivors.length,grades:0,starPass:0,markPass:0,leafRejected:0};
  for (const {adj,grade:upper} of survivors) {
    const high=adj.map(pop);
    const b=[...upper], c=b.map((v,i)=>v-high[i]);

    function fits(mark,support,n,r,center,cost=null) {
      const selected=bits(support);
      const floor=n===9?52:63;
      const B=5*(n-selected.length)+selected.reduce((a,p)=>a+b[p],0);
      let excess=center;
      let loss=selected.reduce((a,p)=>a+7-c[p],0);
      for (const u of bits(ALL ^ (support|1<<mark))) {
        const k=pop(adj[u]&support);
        excess+=Math.max(0,k-2);
        loss+=Math.max(0,2-k);
      }
      return B-excess>=floor && loss<=5*n+28-r-floor &&
        (!cost || excess+selected.reduce((a,p)=>a+cost[p],0)<=(n===9?19:36));
    }

    function grow(mark,cost) {
      const original=adj[mark], initialSize=b[mark];
      const visited=new Set();
      function visit(n,support,r) {
        const key=(n*8+r)*(1<<14)+support;
        if (visited.has(key)) return false;
        visited.add(key);
        const centered=Math.max(0,r+pop(original&support)-2,initialSize-(n-initialSize)-2);
        if (n>=9 && fits(mark,support,n,r,centered,cost)) return true;
        if (n===10) return false;
        if (n===8) {
          const lower=bits(support).reduce((a,p)=>a+cost[p],centered)+bits(ALL^(support|1<<mark)).reduce((a,p)=>a+Math.max(0,pop(adj[p]&support)-2),0);
          if (lower<=2) return true;
        }
        const options=bits(ALL^(support|1<<mark));
        function extend(kept,r1,maxNew) {
          if (visit(n+1,kept,r1)) return true;
          const previous=[];
          for (const p of options) {
            if (adj[p]&kept) continue;
            const support1=kept|1<<p;
            if (visit(n+1,support1,r1)) return true;
            if (maxNew===2 && previous.some(q=>!(adj[p]&1<<q)&&visit(n+1,support1|1<<q,r1))) return true;
            previous.push(p);
          }
          return false;
        }
        return extend(support,r,1) || (n>pop(support) && extend(support,Math.max(0,r-1),2)) ||
          bits(support).some(i=>extend(support^1<<i,r,2));
      }
      return visit(initialSize,original,c[mark]);
    }

    function leafFails(mark) {
      if (b[mark]!==8 || c[mark]!==7) return false;
      const [parent] = bits(adj[mark]);
      if (b[parent]!==9 && b[parent]!==10) return false;
      const vertices = bits(ALL^(adj[parent]|1<<parent));
      for (let i=0;i<vertices.length;i++) for (let j=i+1;j<vertices.length;j++) for (let k=j+1;k<vertices.length;k++) {
        const added=[vertices[i],vertices[j],vertices[k]];
        const support=added.reduce((mask,v)=>mask|1<<v,1<<parent);
        if (added.some(v=>adj[v]&support)) continue;
        if (fits(mark,support,10,5,4)) return false;
      }
      return true;
    }

    const starts = [0,1,2,3];
    function assign(i) {
      if (!starts.every(p=>fits(p,adj[p],10,5,8))) return;
      if (i===14) {
        stats.grades++;
        const cost=b.map((v,j)=>j<4?4:v===9?(c[j]===6?5:2):v===8&&high[j]<=2?3:0);
        if (!starts.every(p=>fits(p,adj[p],10,5,8,cost))) return;
        stats.starPass++;
        if (bits(ALL^15).some(j=>!grow(j,cost))) return;
        stats.markPass++;
        const lowGood=b.every((v,j)=>(v===10&&c[j]===5)||(v===9&&c[j]===6)||(v===8&&c[j]===7)||
          (v===9&&c[j]===5&&pop(adj[j]&15)<4));
        if (lowGood && [4,5].some(leafFails)) { stats.leafRejected++; return; }
        rows.push({name,adj,b:[...b],c:[...c]});
        return;
      }
      for (let g=upper[i];g>=Math.max(6,high[i]);g--) {
        b[i]=g;c[i]=g-high[i];
        assign(i+1);
      }
      b[i]=upper[i];c[i]=upper[i]-high[i];
    }
    assign(6);
  }
  console.log(JSON.stringify({name,stats}));
}
console.log(JSON.stringify({count:rows.length,rows}));
