import ThirdGrid177

/-! One threshold per branch suffices. A missing endpoint means that
    even X = 0 is excluded. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
open StepThree (blocked)

def branchKeys177 (ps : List Point) := ps.map fun p => (p.flags,p.pair)

set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem thirdPartition177 :
    (branchKeys177 secondEnds).Nodup ∧ (branchKeys177 thirdEnds).Nodup ∧ (branchKeys177 blocked).Nodup ∧
    (secondEnds.filter fun p => decide (p ∈ thirdEnds)).length = 65 ∧
    (blocked.filter fun p => p.bound == 0).length = 11 ∧
    (blocked.filter fun p => 0 < p.bound).length = 45 ∧
    (Fork.choices.map fun f => (thirdEnds.filter fun p => p.flags == f).length) =
      [9,10,43,48] := by
  decide +kernel

private theorem endpoints :
    (thirdEnds.all fun p =>
      decide ((p.flags,p.pair) ∈ retainedBranches ∧
        p.bound ≤ maxCrossing p.flags p.pair) &&
      (StepTwo.blocked ++ blocked).all fun q =>
        decide (q.flags = p.flags → q.pair = p.pair → p.bound < q.bound)) = true := by
  decide +kernel

theorem thirdIntervals177 (f : Support) (b : Branch) (X : ℕ) :
    ((f,b),X) ∈ thirdTable ↔ ∃ hi, (⟨f,b,hi⟩ : Point) ∈ thirdEnds ∧ X ≤ hi := by
  refine ⟨thirdEndFor177,?_⟩
  rintro ⟨hi,mem,le⟩
  obtain ⟨good,below⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoints _ mem)
  obtain ⟨kept,upper⟩ := of_decide_eq_true good
  obtain ⟨vb,ret⟩ := mem_retained.mp kept
  have lt (p : Point) (hp : p ∈ StepTwo.blocked ++ blocked)
      (hf : p.flags = f) (hb : p.pair = b) : X < p.bound :=
    lt_of_le_of_lt le (of_decide_eq_true (List.all_eq_true.mp below p hp) hf hb)
  refine (thirdLookup177 f b X).mpr ⟨(secondLookup177 f b X).mpr
    ⟨vb,ret,le.trans upper,?_⟩,fun p hp => lt p (List.mem_append_right _ hp)⟩
  intro bad
  exact lt_irrefl X (lt _ (List.mem_append_left _ bad) rfl rfl)

#print axioms thirdPartition177
#print axioms thirdIntervals177
end Erdos151.Cap21.Paired
