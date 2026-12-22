import Order67ThirteenHighTwelveWordRootCheck

/-! Bound every possible endpoint between a required set and a permitted set of labels. -/
namespace Erdos151.Order67.RankTwelveWord

def cutCost (a c : Array Nat) (x lo hi j : Nat) : Nat :=
  let chosen := 7 - (row c j - pop13 (row a j))
  let omitted := if j = x then 0 else 2 - pop13 (row a j &&& hi)
  if lo.testBit j then chosen else if hi.testBit j then min chosen omitted else omitted

def costBeforeChoices (a c : Array Nat) (x lo hi j : Nat) : Nat :=
  if lo.testBit j then 7 - (row c j - pop13 (row a j))
  else if j = x then 0 else 2 - pop13 (row a j &&& hi)

def mayReach (a c : Array Nat) (x b lo hi : Nat) : Bool :=
  let w := pop13 lo
  let t := pop13 (row a x &&& hi)
  let cost := sumBelow (cutCost a c x lo hi) 13
  let before := sumBelow (costBeforeChoices a c x lo hi) 13
  let leaves := sumBelow (fun j => if hi.testBit j && (pop13 (row a j) == 1) &&
      decide (8 ≤ row c j) then 1 else 0) 13
  anyBelow (fun h =>
    let n := 9+h
    let u := n-b
    let q := b-u-t
    decide (b ≤ n ∧ w ≤ n ∧ pop13 (row a x) ≤ t+u ∧ w ≤ t+2*u ∧ q ≤ n-w ∧
      (n=12 → 4 ≤ leaves) ∧ roof n + max q (2-t) + cost ≤ 5*n+26 ∧
      roof n + max q (2-t) + before ≤ 5*n+26+2*(min (n-q) (t+2*u)-w))) 4

def removeBits (hi bits : Nat) : Nat := hi ^^^ (hi &&& bits)

def intervalSearch (a c : Array Nat) (x b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, lo, hi => mayReach a c x b lo hi
  | depth+1, v, lo, hi =>
    if !mayReach a c x b lo hi then false
    else if !hi.testBit v || lo.testBit v then intervalSearch a c x b depth (v+1) lo hi
    else
      intervalSearch a c x b depth (v+1) (lo ||| 2^v) (removeBits hi (row a v)) ||
      intervalSearch a c x b depth (v+1) lo (removeBits hi (2^v))

def fastRootWindow (a c : Array Nat) (x b : Nat) : Bool :=
  intervalSearch a c x b 13 0 0 (removeBits 8191 (2^x))

end Erdos151.Order67.RankTwelveWord
