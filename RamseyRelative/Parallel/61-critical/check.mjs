// Run with node check.mjs. No inputs or dependencies.
const requireTrue = (p) => { if (!p) throw Error("check failed") }
const n = 45
const diff = [1,3,5,12,19].flatMap(x => [x, n-x])
const adj = (x,y) => diff.includes((x-y+n)%n)
for (const x of diff) for (const y of diff)
  requireTrue(!diff.includes((x+y)%n))
for (let i=0; i<n; ++i) for (let j=0; j<i; ++j) for (let k=0; k<j; ++k)
  requireTrue(!(adj(i,j) && adj(i,k) && adj(j,k)))

// Enumerate all independent sets through 0 by maintaining later candidates.
const sets = Array(12).fill(0)
function extend(size, pool) {
  sets[size]++
  if (size===11) return
  for (let i=0;i<pool.length;i++)
    extend(size+1, pool.slice(i+1).filter(y => !adj(pool[i],y)))
}
extend(1, Array.from({length:44},(_,i)=>i+1).filter(y=>!adj(0,y)))

// Independently enumerate ordered gap lists. Count a prefix if its
// closing gap gives a valid cycle. Check every consecutive suffix sum
// on extension, with both directions included in the forbidden list.
const gaps = Array(12).fill(0)
const allowed = d => ![1,3,5,12,19,26,33,40,42,44].includes(d)
function append(path, left) {
  if (allowed(left)) gaps[path.length+1]++
  if (path.length===10) return
  next: for (let d=2; d<=left-2; d++) {
    if (!allowed(d)) continue
    let s=d
    for(let j=path.length-1;j>=0;j--) {
      s+=path[j]
      if (!allowed(s)) continue next
    }
    append([...path,d],left-d)
  }
}
append([],45)
requireTrue(sets.join()===gaps.join() && sets[11]===0 && sets[10]>0)
console.log("rooted independent sets", sets.slice(1).join(" "))

// Independent arithmetic check of the six estimates in Rank section 2.
// Maximize the positive errors by unbounded knapsack, relaxing all
// compatibility constraints between different extra witnesses.
for (const [h,b,l,bound] of [[8,2,4,0],[8,1,6,2],[8,0,8,6],
                             [9,1,2,2],[9,0,3,6],[10,0,0,8]]) {
  let largest=0
  for(let m=h; m<=Math.floor(h*h/4); m++) {
    const budget=13*h-84+2*l-2*m
    if (budget<0) continue
    const dp=Array(budget+1).fill(0)
    for(let t=3; t<=h; t++) {
      const e=Math.min(Math.floor(t*t/4),m-h+t)
      const g=Math.max(0,2*e-4*t+6)
      for(let w=t-2; w<=budget; w++)
        dp[w]=Math.max(dp[w],dp[w-(t-2)]+g)
    }
    largest=Math.max(largest,dp[budget])
  }
  const triple=3*(2+8*h+2*l)+2*h*b+bound
  requireTrue(largest<=bound && triple<258)
  console.log("h b max-error upper-6N",h,b,largest,triple)
}
