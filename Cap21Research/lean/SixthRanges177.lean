import SixthGrid177
import FourthRanges177

/-! One threshold per branch suffices. A missing endpoint means that
    even X = 0 is excluded. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
open StepSix (blocked)



set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem sixthPartition177 :
    (branchKeys177 fourthEnds).Nodup ∧ (branchKeys177 sixthEnds).Nodup ∧ (branchKeys177 blocked).Nodup ∧
    (fourthEnds.filter fun p => decide (p ∈ sixthEnds)).length = 90 ∧
    (blocked.filter fun p => p.bound == 0).length = 2 ∧
    (blocked.filter fun p => 0 < p.bound).length = 17 ∧
    (Fork.choices.map fun f => (sixthEnds.filter fun p => p.flags == f).length) =
      [9,9,43,46] := by
  decide +kernel

private theorem endpoints :
    (sixthEnds.all fun p =>
      decide ((p.flags,p.pair) ∈ retainedBranches ∧
        p.bound ≤ maxCrossing p.flags p.pair) &&
      (StepTwo.blocked ++ StepThree.blocked ++ StepFour.blocked ++ blocked).all fun q =>
        decide (q.flags = p.flags → q.pair = p.pair → p.bound < q.bound)) = true := by
  decide +kernel

theorem sixthIntervals177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ sixthTable ↔ ∃ hi, (⟨f,b,hi⟩ : Point) ∈ sixthEnds ∧ X ≤ hi := by
  refine ⟨sixthEndFor177,?_⟩
  rintro ⟨hi,mem,le⟩
  obtain ⟨good,below⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoints _ mem)
  obtain ⟨kept,upper⟩ := of_decide_eq_true good
  obtain ⟨vb,ret⟩ := mem_retained.mp kept
  have lt (p : Point) (hp : p ∈ StepTwo.blocked ++ StepThree.blocked ++ StepFour.blocked ++ blocked)
      (hf : p.flags = f) (hb : p.pair = b) : X < p.bound :=
    lt_of_le_of_lt le (of_decide_eq_true (List.all_eq_true.mp below p hp) hf hb)
  refine (sixthLookup177 f b X).mpr ⟨(fourthLookup177 f b X).mpr
    ⟨(thirdLookup177 f b X).mpr ⟨(secondLookup177 f b X).mpr ⟨vb,ret,le.trans upper,?_⟩,?_⟩,?_⟩,?_⟩
  · intro bad
    exact lt_irrefl X (lt ⟨f,b,X⟩ (by simp [bad]) rfl rfl)
  · intro p hp
    exact lt p (by simp [hp])
  · intro p hp
    exact lt p (by simp [hp])
  · intro p hp
    exact lt p (by simp [hp])

#print axioms sixthPartition177
#print axioms sixthIntervals177
end Erdos151.Cap21.Paired
