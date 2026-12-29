// Run with Node.js, no packages. All labels are integers.
function check(p) { if (!p) throw Error("check failed") }
const pos = [8,12,14,17], neg = pos.map(x=>35-x), steps = pos.concat(neg)
const range = n => Array.from({length:n},(_,i)=>i)
function verify(family,size,avoid) {
  const a=family.flat()
  check(new Set(a).size===a.length)
  check(a.every(x=>x>0 && x<35 && !avoid.includes(x)))
  for (const b of family) {
    check(b.length===size)
    for (const x of b) for (const y of b) check(!steps.includes((x-y+35)%35))
  }
}
const halves=[[1,2,3,4,5,6,7,8],[9,10,12,14,15,16,19,25],[11,13,17,20,22,24,26,33]]
verify(halves,8,neg)
verify(halves.map(b=>b.map(x=>35-x)),8,pos)
verify([[1,2,3,4,5,6,7],[9,10,11,13,15,16,20],[19,22,24,25,26,28,29]],7,steps)
verify(range(4).map(i=>range(8).map(j=>8*i+j+1)),8,[])

// W_i = {2i,2i+1}, p_i = 10+i. Outside deletions elsewhere do
// not affect this incidence test. Enumerate all ternary spoke signs.
const rim=range(5), next=i=>(i+1)%5, W=i=>[2*i,2*i+1]
const opt=(i,Y)=>{
  const [a,b]=W((i+4)%5), [c,d]=W(i), e=10+i
  const left=[a,b,c,d,e].filter(x=>!Y.includes(x))
  const edges=[[a,d],[d,b],[b,c],[c,e],[e,a]].filter(([x,y])=>left.includes(x)&&left.includes(y))
  const result=[]
  for(let code=0;code<3**left.length;code++){
    const sign=Array(15).fill(0)
    left.forEach((x,j)=>sign[x]=Math.floor(code/(3**j))%3-1)
    if(edges.every(([x,y])=>sign[x]+sign[y]===0)) result.push(sign)
  }
  return result
}
function payment(J,Y){
  const options=J.map(i=>opt(i,Y)), chosen=[]
  function dfs(t){
    if(t===J.length) return J.every(i=>!chosen[next(i)] ||
      W(i).every(x=>Y.includes(x)||chosen[i][x]===-1||chosen[next(i)][x]===-1))
    for(const s of options[t]){chosen[J[t]]=s; if(dfs(t+1)) return true}
    return false
  }
  return dfs(0)
}
const holes=[[]]
for(let i=0;i<15;i++){
  holes.push([i])
  for(let j=0;j<i;j++) holes.push([i,j])
}
let tests=0
for(let mask=0;mask<32;mask++){
  const J=rim.filter(i=>mask&(1<<i))
  for(const Y of holes) if(J.length-Y.length>=3){
    check(!payment(J,Y))
    tests++
  }
}
check(tests===211)
console.log('4 certificate families passed, '+tests+' rim and deletion pairs, 0 payments')

// Independent control. Build local adjacencies from the two-pair
// definition. Enumerate possible unions of negative shores, treating
// holes as already covered. Every blank connected component of a
// residual path can be coloured without losing any payment. An
// untouched odd pentagon has to stay blank.
const size=m=>m.toString(2).split("1").length-1
let visits=0,success=0
for(let holesMask=0;holesMask<(1<<15);holesMask++){
  if(size(holesMask)>2) continue
  const choices=[]
  for(let i=0;i<5;i++){
    const a=2*((i+4)%5), b=2*i
    const points=[a,a+1,b,b+1,10+i].filter(x=>!(holesMask>>x&1))
    const adjacent=(x,y)=>x>=10||y>=10 ? Math.min(x,y)%2===0 :
      Math.floor(x/2)!==Math.floor(y/2)&&(x%2===1||y%2===1)
    const rows=[0]
    for(let subset=0;subset<(1<<points.length);subset++){
      const neg=points.reduce((u,x,j)=>subset>>j&1 ? u|(1<<x) : u,0)
      if(points.every(x=>points.every(y=>x===y||!adjacent(x,y)||
        (neg>>x&1)!==(neg>>y&1)))) rows.push(neg)
    }
    choices.push(rows)
  }
  for(let m=0;m<32;m++){
    if(size(m)-size(holesMask)<3) continue
    visits++
    let need=0, unions=new Set([holesMask])
    for(let i=0;i<5;i++) if(m>>i&1){
      if(m>>((i+1)%5)&1) need|=3<<(2*i)
      unions=new Set([...unions].flatMap(u=>choices[i].map(z=>z|u)))
    }
    if([...unions].some(u=>(u&need)===need)) success++
  }
}
check(visits===211&&success===0)
console.log('Independent shore unions: '+visits+' cases, '+success+' payments')
