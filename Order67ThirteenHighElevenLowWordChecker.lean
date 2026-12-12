import Order67ThirteenHighTwelveWordScreen

/-! Integer checking of grade-nine probe rows and low masks on thirteen labels.
The per-root minimum may be negative. Each low's score allows independent
reuse at every compatible root. -/
namespace Erdos151.Order67.RankElevenLowWord
open RankTwelveWord

structure RowCost where
  support : Nat
  order : Nat
  beta : Nat
  costs : List (Nat × Nat)
  deriving Inhabited

structure Certificate where
  graph : Array Nat
  nines : Nat
  base : Array Nat
  credits : Array Int
  probes : Array (List RowCost)
  cap : Nat

def Certificate.rows (c : Certificate) (i : Nat) := c.probes[i]?.getD []
def Certificate.credit (c : Certificate) (i : Nat) := c.credits[i]?.getD 0
def contacts (c : Certificate) (s i : Nat) := pop13 (row c.graph i &&& s)
def retainedCount (c : Certificate) (s i n : Nat) := 18-n-contacts c s i
def allowance (c : Certificate) (s i n : Nat) :=
  pop13 (s &&& (8191 ^^^ c.nines)) + (6*n-47) + (contacts c s i + retainedCount c s i n - 2) +
    sumBelow (fun j => if i = j || s.testBit j then 0 else contacts c s j-2) 13

def rowAllowed (c : Certificate) (s i n : Nat) : Bool :=
  !s.testBit i && decide (pop13 s ≤ n) &&
    decide (pop13 (row c.graph i) ≤ contacts c s i + (n-9)) &&
    decide (pop13 s ≤ contacts c s i + 2*(n-9)) &&
    decide (allowance c s i n ≤ 4*pop13 s)

def costValid (c : Certificate) (i : Nat) (p : RowCost) : Bool :=
  let s := p.support
  let n := p.order
  let paid : Nat := (p.costs.map (fun (j,a) => a*(2-contacts c s j))).sum
  let k := p.costs.foldl (fun t v => max t v.2) 0
  let slack := 4*pop13 s-allowance c s i n
  decide (c.credit i ≤ (Int.ofNat (p.beta*retainedCount c s i n)) - paid - (k*slack : Nat)) &&
    p.costs.all (fun (j,_) => decide (j < 13 ∧ j ≠ i) && !s.testBit j) &&
    (p.costs.map Prod.fst).eraseDups.length == p.costs.length

def pay (c : Certificate) (i m : Nat) : Nat :=
  if !m.testBit i then 0 else
    (c.rows i).foldl (fun best p =>
      if p.support &&& m = 0 then
        max best (p.beta - (p.costs.map (fun (j,a) => if m.testBit j then a else 0)).sum)
      else best) 0

def lowScore (c : Certificate) (m : Nat) :=
  sumBelow (fun j => (if m.testBit j then row c.base j else 0) +
    (if c.nines.testBit j then pay c j m else 0)) 13

def lowMaskOK (c : Certificate) (m : Nat) : Bool :=
  !independent c.graph m || decide (5 < pop13 m) || decide (lowScore c m ≤ c.cap)

def rowsCover (c : Certificate) (s : Nat) : Bool :=
  !independent c.graph s || !(anyBelow (fun i => c.nines.testBit i && [9,10,11].any (fun n =>
    rowAllowed c s i n && !(c.rows i).any (fun p => p.support == s && p.order == n))) 13)

def lowerScore (c : Certificate) : Int :=
  Int.ofNat (sumBelow (fun j => row c.base j *
    ((if c.nines.testBit j then 9 else 6) - pop13 (row c.graph j))) 13) +
  ((List.range 13).map (fun i => if c.nines.testBit i then c.credit i else 0)).sum

def weightsOK (c : Certificate) : Bool :=
  (List.range 13).all (fun i => !c.nines.testBit i || (c.rows i).all (costValid c i))

end Erdos151.Order67.RankElevenLowWord
