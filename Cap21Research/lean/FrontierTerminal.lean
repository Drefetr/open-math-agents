import PairedBridge
import FrontierPlan

/-! Combine the two child comparisons before bounding any host.
    This keeps both terminal degrees even on initially inactive vertices. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Adaptive Erdos151.PriceCheck Erdos151.PriceCheck.Paired
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U : ℤ}

set_option maxHeartbeats 1600000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) (d : Offer) :
    let v := fun i => graphDegree (PaidDeletion.side (untrimmed good) i)
    (∀ i y, v i y ≤ M.C) ∧
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      (∑ y ∈ univ \ activeSet G,
        (M.line d.b k false (v false y) + M.line d.b k false (v true y))) +
      (∑ y ∈ T.erase z ∩ activeSet G,
        (M.line d.b k true (v false y) + M.line d.b k true (v true y))) := by
  intro v
  let F := T.erase z
  let I := univ \ activeSet G
  let S := F ∩ activeSet G
  have sz : F.card = M.n-1-k := by
    have := (accounting L.walk).1
    unfold F
    omega
  have data (i : Bool) := sideDegrees (k:=k) floor sz (side_triangleFree (untrimmed good) i)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed good) i cap)
  have degree (i : Bool) (y) : v i y ≤ M.C := (data i).1 y
  have inside : I ⊆ F := s.inactiveRemain
  have split : I ∪ S = F := by
    ext y
    by_cases hy : y ∈ activeSet G
    · simp [I,S,hy]
    · have keep := inside (mem_sdiff.mpr ⟨mem_univ y,hy⟩)
      simp [I,S,hy,keep]
  have apart : Disjoint I S := disjoint_left.mpr fun _ i u => (mem_sdiff.mp i).2 (mem_inter.mp u).2
  have combine (f : Fin M.n → ℤ) : ∑ y ∈ F, f y = (∑ y ∈ I, f y) + ∑ y ∈ S, f y := by
    rw [← sum_union apart, split]
  have mass : (∑ y ∈ F, (v false y : ℤ)) + (∑ y ∈ F, (v true y : ℤ)) =
      graphWidth G - p - 2*a := by
    unfold v
    rw [(data false).2.2,(data true).2.2,raw_terminal_width L.walk good]
    omega
  have load : (∑ y ∈ I, (v false y : ℤ)) + (∑ y ∈ I, (v true y : ℤ)) =
      loadOn G univ (univ \ activeSet G)-U := by
    unfold v I
    rw [← L.bill,walk_inactive_load L.walk good]
    omega
  have positive (i : Bool) : 0 ≤ (d.b.z:ℤ) * ∑ y ∈ F, comparison M k (v i y) :=
    mul_nonneg (Int.natCast_nonneg _) (data i).2.1
  refine ⟨degree,?_⟩
  have pos0 := positive false
  have pos1 := positive true
  rw [combine,combine] at mass
  rw [combine] at pos0 pos1
  rw [← mass,← load]
  simp only [comparison,sum_add_distrib,sum_sub_distrib,← mul_sum] at pos0 pos1
  change _ ≤ (∑ y ∈ I, (M.line d.b k false (v false y) + M.line d.b k false (v true y))) +
    ∑ y ∈ S, (M.line d.b k true (v false y) + M.line d.b k true (v true y))
  simp only [Model.line,if_true,Bool.false_eq_true,if_false,sub_zero,sum_add_distrib,
    sum_sub_distrib,← mul_sum]
  linarith only [pos0,pos1]

#print axioms terminal
end
end Erdos151.Cap21.Limit.Frontier
