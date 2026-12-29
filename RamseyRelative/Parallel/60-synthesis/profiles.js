"use strict";
function assert(b,why){if(!b)throw Error(why)}
function pop(x){let y=0;for(;x;x&=x-1)y++;return y}
function make(n,edges){
let a=Array(n).fill(0);for(let [i,j] of edges){if(i==j || a[i]&a[j])throw Error("triangle"); a[i]|=1<<j; a[j]|=1<<i}
let al=new Uint8Array(1<<n)
for(let x=1;x<al.length;x++){let i=31-Math.clz32(x&-x),y=x&x-1;al[x]=Math.max(al[y],1+al[y&~a[i]])}
return al}
function subs(x,fn){for(let i=x;;i=i-1&x){fn(i);if(!i)break}}


// Test the fifteen sites of 54 against every set of unavailable ports.
{
  let E=['05','52','23','36','60','14'].map(x=>[+x[0],+x[1]]);
  const rows=['01','024','345','156','012','34','135','246'];
  rows.forEach((r,i)=>{for(let j of r)E.push([7+i,+j])});
  for(let ij of ['01','03','12','20','31'])E.push([7+(+ij[0]),11+(+ij[1])]);
  let a=make(15,E), counts=Array(6).fill(0);
  subs(32767,x=>{if(pop(x)===a[x])counts[a[x]]++});
  subs(15,s=>{
    let allowed=32767;
    [15<<7,15<<11,7,56].forEach((mask,i)=>{if(s>>i&1)allowed^=mask});
    let credit=(s&3)===3?0:((s&3)===0 && (s&12)!==12)?2:1;
    assert(a[allowed]<=3+credit,'54');
  });
  console.log('54',E.length,counts.join(','));
}
// Two copies in 52. Order A1..5, B1..5, d1..3,e,f.
{
  let E=[[10,13],[11,14],[13,14]];
  for(let i=0;i<5;i++)for(let j=0;j<5;j++){
    if(!(i<2&&j>=2&&j<4 || i>=2&&i<4&&j<2 || i===4&&j===4))E.push([i,j+5]);
  }
  for(let i=0;i<4;i++)E.push([i,i<2?13:14],[5+i,i<2?14:13]);
  let a=make(15,E), count=0,hist=Array(5).fill(0);
  subs(32767,x=>{if(a[x]===pop(x))count++});
  const b=x=>pop(x)-Number(pop(x)>=4||x===26);
  subs(31,x=>subs(31,y=>{
    let allowed=x|(y<<5)|((x&y&7)<<10)|(3<<13);
    let slack=b(x)+b(y)+1-a[allowed];
    assert(slack>=0&&slack<hist.length,'52');
    hist[slack]++;
  }));
  console.log('52',count,hist.join(','));
}
// Entropy comparisons from 57, using no floating point logarithms.
{
  const E=(n,k)=>[n**n,k**k*(n-k)**(n-k)];
  let [a,b]=E(600n,200n),[c,d]=E(398n,99n),[e,f]=E(300n,100n);
  let [g,i]=E(100n,34n),[j,k]=E(200n,34n);
  assert(a*d<(1n<<230n)*b*c,'57 first');
  assert(e*i*k>(1n<<40n)*f*g*j,'57 second');
  console.log('57 both strict inequalities');
}
// Sharpness for a restricted rule using only U,V and a single
// additional unit of refill. The necessary tests ignore all other rows.
function test(n,w,h,c) {
  c.bodies++;
  let sets=[];subs((1<<n)-1,x=>{if(pop(x)===w[x])sets.push(x)});
  let options=[];
  function extend(p,start){
    if(p.length===h+1){options.push(p);return}
    // Include repetitions and empty neighbourhoods. For every subset
    // using the newest vertex, test the bound on W plus that group.
    trial:for(let k=start;k<sets.length;k++){
      for(let x=0;x<1<<p.length;x++){
        let t=sets[k];
        for(let i=0;i<p.length;i++)if(x>>i&1)t|=p[i];
        if(1+pop(x)+w[((1<<n)-1)^t]>h+1)continue trial;
      }
      extend([...p,sets[k]],k);
    }
  }
  extend([],0);
  if(options.length)c.extensible++;
  c.groups+=options.length;
  let width=h+1;
  for(let p of options)for(let q of options){
    c.pairs++;
    let witness=false;
    // Put every possible cross edge in. Even then seek h+3 points.
    for(let a=0;a<1<<width&&!witness;a++)for(let b=0;b<1<<width&&!witness;b++){
      let allowed=true, forbidden=0;
      for(let i=0;i<width;i++){
        if(a>>i&1)for(let j=0;j<width;j++)if((b>>j&1)&&!(p[i]&q[j]))allowed=false;
        if(a>>i&1)forbidden|=p[i];
        if(b>>i&1)forbidden|=q[i];
      }
      if(allowed&&pop(a)+pop(b)+w[((1<<n)-1)^forbidden]>=h+3)witness=true;
    }
    assert(witness,'possible improvement');
  }
}
function pentagon(){return [[0,1],[1,2],[2,3],[3,4],[4,0]]}
for(let h of [2,3]){
 let c={bodies:0,extensible:0,groups:0,pairs:0};
 let pent=make(5,pentagon());
 if(h===2)test(5,pent,h,c);
 else for(let d of [2,3]){
   // Degree two and a pentagon, or cubic and a four-point path.
   let r=7-d,F=d===2?pentagon():[[0,1],[1,2],[2,3]],al=make(r,F);
   for(let j=0;j<d;j++)F.push([7,r+j]);
   let poss=[];
   subs((1<<r)-1,x=>{if(pop(x)===al[x]&&pop(x)>=d-1&&pop(x)<=2)poss.push(x)});
   function assign(j,E,start){
     if(j===d){
       let deg=Array(8).fill(0);
       for(let [a,b] of E){deg[a]++;deg[b]++}
       if(Math.min(...deg)!==d||Math.max(...deg)>3)return;
       let w=make(8,E);
       if(w[255]===3)test(8,w,h,c);
       return;
     }
     for(let k=start;k<poss.length;k++){
       let edges=E.slice();
       for(let i=0;i<r;i++)if(poss[k]>>i&1)edges.push([r+j,i]);
       assign(j+1,edges,k);
     }
   }
   assign(0,F,0);
 }
 console.log('port bound',h,JSON.stringify(c));
}
