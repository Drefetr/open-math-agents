// Verify the hypotheses of the final two ordinary-private contradictions.
const fs=require('node:fs');
const data=fs.readFileSync(process.argv[2]);
const result=JSON.parse(data.toString(data[0]===255?'utf16le':'utf8').trim());
const bits=m=>Array.from({length:14},(_,i)=>i).filter(i=>m&1<<i);
const stats={cases:0,soleHighExtra:0,twoHighExtrasNonprivate:0};
for(const {adj,profile,results} of result.remains){
  const f=profile.findIndex(([b,c])=>b===7&&c===6)+1;
  if(!f||profile.filter(([b,c])=>b===9&&c===6).length!==5)throw Error('Uncovered F profile.');
  for(const {ord,grades,hs,ell,df} of results){
    stats.cases++;
    if(df!==10||hs.some(i=>bits(adj[i]).length>4))throw Error('Uncovered ordinary degree or extra grade.');
    if(grades.some((b,i)=>b===10&&i!==0))throw Error('Not the sole-D case.');
    if(ell===8&&hs.length===1){stats.soleHighExtra++;continue;}
    if(ell!==7||hs.length!==2||(ord[hs[0]]&1<<hs[1]))throw Error('Uncovered F extra link.');
    if(hs.some(i=>bits(ord[i]&adj[0]).length<2))throw Error('Uncovered ordinary private candidate.');
    stats.twoHighExtrasNonprivate++;
  }
}
if(stats.cases!==result.stats.linkPass)throw Error('Incomplete residual dump.');
console.log(JSON.stringify(stats));
