import FourthGrid177
import ThirdRanges177

/-! One threshold per branch suffices. A missing endpoint means that
    even X = 0 is excluded. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
open StepFour (blocked)



set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem fourthPartition177 :
    (branchKeys177 thirdEnds).Nodup ∧ (branchKeys177 fourthEnds).Nodup ∧ (branchKeys177 blocked).Nodup ∧
    (thirdEnds.filter fun p => decide (p ∈ fourthEnds)).length = 18 ∧
    (blocked.filter fun p => p.bound == 0).length = 1 ∧
    (blocked.filter fun p => 0 < p.bound).length = 91 ∧
    (Fork.choices.map fun f => (fourthEnds.filter fun p => p.flags == f).length) =
      [9,10,43,47] := by
  decide +kernel

private theorem endpoints :
    (fourthEnds.all fun p =>
      decide ((p.flags,p.pair) ∈ retainedBranches ∧
        p.bound ≤ maxCrossing p.flags p.pair) &&
      (StepTwo.blocked ++ StepThree.blocked ++ blocked).all fun q =>
        decide (q.flags = p.flags → q.pair = p.pair → p.bound < q.bound)) = true := by
  decide +kernel

theorem fourthIntervals177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ fourthTable ↔ ∃ hi, (⟨f,b,hi⟩ : Point) ∈ fourthEnds ∧ X ≤ hi := by
  refine ⟨fourthEndFor177,?_⟩
  rintro ⟨hi,mem,le⟩
  obtain ⟨good,below⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoints _ mem)
  obtain ⟨kept,upper⟩ := of_decide_eq_true good
  obtain ⟨vb,ret⟩ := mem_retained.mp kept
  have lt (p : Point) (hp : p ∈ StepTwo.blocked ++ StepThree.blocked ++ blocked)
      (hf : p.flags = f) (hb : p.pair = b) : X < p.bound :=
    lt_of_le_of_lt le (of_decide_eq_true (List.all_eq_true.mp below p hp) hf hb)
  refine (fourthLookup177 f b X).mpr ⟨(thirdLookup177 f b X).mpr
    ⟨(secondLookup177 f b X).mpr ⟨vb,ret,le.trans upper,?_⟩,?_⟩,?_⟩
  · intro bad
    exact lt_irrefl X (lt ⟨f,b,X⟩ (by simp [bad]) rfl rfl)
  · intro p hp
    exact lt p (by simp [hp])
  · intro p hp
    exact lt p (by simp [hp])

#print axioms fourthPartition177
#print axioms fourthIntervals177
end Erdos151.Cap21.Paired
