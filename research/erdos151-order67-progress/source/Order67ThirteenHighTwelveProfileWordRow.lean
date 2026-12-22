import Order67ThirteenHighTwelveWordIntervals
import Order67ThirteenHighTwelveSuppliedDegreeScreen

/-! Raw score on a concrete high support, retaining the cost of an extra initial neighbour. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

def probeScore (p : Profile) (s : Nat) : Nat :=
  sumBelow (fun j => if s.testBit j then row p.grades j - 5 else 0) 13

def probeExcess (p : Profile) (s : Nat) : Nat :=
  sumBelow (fun j => if s.testBit j then 0 else pop13 (row p.rows j &&& s)-2) 13

def rawRowBudget (w degree t score spent b extra n excess : Nat) : Bool :=
  let u := n-(b+extra)
  decide (b+extra ≤ n ∧ w ≤ n ∧ degree ≤ t+u ∧ w ≤ t+2*u ∧
    roof n + spent + (b-u-max 2 t) + excess ≤ 5*n+score)

def rawRowAt (p : Profile) (s i b extra n excess : Nat) : Bool :=
  rawRowBudget (pop13 s) (pop13 (row p.rows i)) (pop13 (row p.rows i &&& s))
    (probeScore p s) (probeExcess p s) b extra n excess

def rawProfileRow (p : Profile) (s i b extra n excess : Nat) : Bool :=
  !s.testBit i && independent p.rows s && decide (9 ≤ n ∧ n ≤ 12) && rawRowAt p s i b extra n excess

end Erdos151.Order67.RankTwelveProfile
