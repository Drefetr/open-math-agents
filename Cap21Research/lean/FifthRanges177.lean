import FifthInterval
import FourthRanges177
import FourthEnds177

/-! Use the exact previous grid. The new lower certificates even retain
    the four original labels, H, A and Z at both ends of each interval. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.PriceCheck.Paired.Live Second
open Maximum (Point)
open Layers (Branch)
open Fork (Support)

abbrev fifthTable := fourthTable
abbrev fifthEnds := fourthEnds

theorem fifthSize177 :
    fifthEnds.length = 109 ∧ fifthTable.Nodup ∧ fifthTable.length = 1867 ∧
    (Fork.choices.map fun f => (fifthTable.filter fun u => u.1.1 == f).length) =
      [209,213,705,740] :=
  ⟨fourthGrid177.1,fourthSize177⟩

theorem fifthIntervals177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ fifthTable ↔ ∃ hi, (⟨f,b,hi⟩ : Point) ∈ fifthEnds ∧ X ≤ hi :=
  fourthIntervals177 f b X

def unchanged (v : State) := v.e = v.x.excess ∧ v.B = v.x.b

def standardFive (v w t r : State) :=
  unchanged v ∧ unchanged w ∧ unchanged t ∧ unchanged r ∧
    r.x.m = 9 ∧ r.x.b = 12 ∧ (r.x.a = 3 ∨ r.x.a = 4) ∧ r.x.q = 9 ∧ r.e = 1

instance (v w t r : State) : Decidable (standardFive v w t r) := by
  unfold standardFive unchanged
  infer_instance

def fiveEnds (p : Point) :=
  ∃ h a z v w t r,
    StepFour.Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w t ∧
    StepFour.Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w t ∧
    StepFive.Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w t r ∧
    StepFive.Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w t r ∧
    standardFive v w t r

#print axioms fifthSize177
#print axioms fifthIntervals177
end Erdos151.Cap21.Paired
