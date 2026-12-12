import Order67ThirteenHighTwelveWordIntervals

/-! Finite support search for graphs with specified marked high labels. -/
namespace Erdos151.Order67.RankTwelveWord

def positiveEndpointAt (a cap : Array Nat) (marks x b s n : Nat) : Bool :=
  let u := n-b
  let t := pop13 (row a x &&& s)
  let w := pop13 s
  let q := b-u-t
  decide (b ≤ n ∧ w ≤ n ∧ pop13 (row a x) ≤ t+u ∧ w ≤ t+2*u ∧ q ≤ n-w) &&
    decide (roof n + max q (2-t) + sumBelow (fun j =>
      if s.testBit j then 7-(row cap j - pop13 (row a j))
      else if j = x then 0 else 2-pop13 (row a j &&& s)) 13 ≤ 5*n+26+pop13 (marks &&& s))

def positiveRootAt (a cap : Array Nat) (marks x b s : Nat) : Bool :=
  !s.testBit x && independent a s && anyBelow (fun h => positiveEndpointAt a cap marks x b s (9+h)) 4

def positiveRootWindow (a cap : Array Nat) (marks x b : Nat) : Bool := anyBelow (positiveRootAt a cap marks x b) 8192

def positiveMayReach (a c : Array Nat) (marks x b lo hi : Nat) : Bool :=
  let w := pop13 lo
  let t := pop13 (row a x &&& hi)
  let cost := sumBelow (cutCost a c x lo hi) 13
  let before := sumBelow (costBeforeChoices a c x lo hi) 13
  anyBelow (fun h =>
    let n := 9+h
    let u := n-b
    let q := b-u-t
    decide (b ≤ n ∧ w ≤ n ∧ pop13 (row a x) ≤ t+u ∧ w ≤ t+2*u ∧ q ≤ n-w ∧
      roof n + max q (2-t) + cost ≤ 5*n+26+pop13 (marks &&& hi) ∧
      roof n + max q (2-t) + before ≤ 5*n+26+pop13 (marks &&& hi)+2*(min (n-q) (t+2*u)-w))) 4

def positiveIntervalSearch (a c : Array Nat) (marks x b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, lo, hi => positiveMayReach a c marks x b lo hi
  | depth+1, v, lo, hi =>
    if !positiveMayReach a c marks x b lo hi then false
    else if !hi.testBit v || lo.testBit v then positiveIntervalSearch a c marks x b depth (v+1) lo hi
    else
      positiveIntervalSearch a c marks x b depth (v+1) (lo ||| 2^v) (removeBits hi (row a v)) ||
      positiveIntervalSearch a c marks x b depth (v+1) lo (removeBits hi (2^v))

def positiveFastRootWindow (a c : Array Nat) (marks x b : Nat) : Bool :=
  positiveIntervalSearch a c marks x b 13 0 0 (removeBits 8191 (2^x))

end Erdos151.Order67.RankTwelveWord
