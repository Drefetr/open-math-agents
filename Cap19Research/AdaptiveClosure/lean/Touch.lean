import AdaptiveCap

/-!
The complement of a walk remainder records actual deletions.  Its live set
can shrink by more.  Price the two sets separately, using exactly the marked
cut in the energy identity to count survivors affected by marked edges.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {P X : Finset (Fin n)} {r : ℤ}

private theorem transpose_bare (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :
    (∑ y ∈ liveSet G P, into (bare G) (univ \ P) y) ≤
    ∑ y ∈ univ \ P, into (bare G) (liveSet G univ) y := by
  have sub : liveSet G P ⊆ liveSet G univ := liveSet_subset (subset_univ _)
  unfold into
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have eq : (∑ y ∈ liveSet G P, incidence (bare G) y x) = into (bare G) (liveSet G P) x := by
    apply sum_congr rfl
    intro y _
    simp only [incidence, (bare G).adj_comm (u := y) (v := x)]
  exact eq.trans_le (into_mono (bare G) sub x)

/-- If none of the live vertices reaches the threshold, every initially
qualifying survivor must have lost a marked or bare contact. -/
private theorem touched_survivors
    (high : ∀ y ∈ X, adaptiveScore C G univ y ≤ -r)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    (∑ y ∈ liveSet G P, if y ∈ X then (1 : ℤ) else 0) ≤
      cutMass (markedGraph G) (liveSet G P) (liveSet G univ \ liveSet G P) +
      ∑ y ∈ univ \ P, into (bare G) (liveSet G univ) y := by
  apply le_trans _ (add_le_add_right (transpose_bare G P) _)
  unfold cutMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have im := into_nonneg (markedGraph G) (liveSet G univ \ liveSet G P) y
  have ib := into_nonneg (bare G) (univ \ P) y
  split
  · rename_i hx
    have a := high y hx
    have b := low y hy
    have decomp (F : SimpleGraph (Fin n)) {U V : Finset (Fin n)} (h : U ⊆ V) :
        into F (V \ U) y + into F U y = into F V y := sum_sdiff h
    have hm := decomp (markedGraph G) (liveSet_subset (G := G) (subset_univ P))
    have hb := decomp (bare G) (subset_univ P)
    unfold adaptiveScore gapAt shortfall deficit extraAt at a b
    omega
  · omega

/-- Every lost high-score vertex pays at least one excess unit. For the
actual deletions retain the surplus over one to discount bare contacts. -/
private theorem touched_lost (h4 : G.CliqueFree 4) (cap : graphCap G C) (hr : 1 ≤ r)
    (sub : X ⊆ liveSet G univ)
    (hi : ∀ y ∈ X, adaptiveScore C G univ y ≤ -r)
    (erased : univ \ P ⊆ X) :
    (∑ y ∈ liveSet G univ \ liveSet G P, if y ∈ X then (1 : ℤ) else 0) +
      (∑ y ∈ univ \ P, extraAt G univ y) ≤
      lostWeight G P univ + ((univ \ P).card : ℤ) := by
  have inLost : univ \ P ⊆ liveSet G univ \ liveSet G P := by
    intro y hy
    exact mem_sdiff.mpr ⟨sub (erased hy), fun h => (mem_sdiff.mp hy).2 (mem_filter.mp h).1⟩
  have compare :
      (∑ y ∈ univ \ P, (extraAt G univ y - if y ∈ X then 1 else 0)) ≤
      ∑ y ∈ liveSet G univ \ liveSet G P, (extraAt G univ y - if y ∈ X then 1 else 0) := by
    apply sum_le_sum_of_subset_of_nonneg inLost
    intro y hy _
    obtain ⟨ep,lim⟩ := deficit_bounds h4 cap (mem_sdiff.mp hy).1
    split
    · rename_i h
      have a := hi y h
      unfold adaptiveScore gapAt shortfall at a
      omega
    · omega
  have cnt : (∑ y ∈ univ \ P, if y ∈ X then (1 : ℤ) else 0) =
      ((univ \ P).card : ℤ) := by
    rw [sum_ite_mem, inter_eq_left.mpr erased]
    simp
  rw [sum_sub_distrib, sum_sub_distrib, cnt] at compare
  unfold lostWeight
  unfold extraAt at *
  omega

private theorem price_deleted (G : SimpleGraph (Fin n)) (z : ℤ) (erased : univ \ P ⊆ X) :
    (∑ y ∈ univ \ P, into (bare G) (liveSet G univ) y) + ((univ \ P).card : ℤ) -
      (∑ y ∈ univ \ P, extraAt G univ y) ≤
      z * ((univ \ P).card : ℤ) +
      ∑ y ∈ X, max 0 (into (bare G) (liveSet G univ) y + 1 - extraAt G univ y - z) := by
  let cost (y) := into (bare G) (liveSet G univ) y + 1 - extraAt G univ y - z
  have cmp : (∑ y ∈ univ \ P, cost y) ≤ ∑ y ∈ X, max 0 (cost y) := by
    refine le_trans (sum_le_sum fun y _ => le_max_right 0 (cost y)) ?_
    exact sum_le_sum_of_subset_of_nonneg erased fun y _ _ => le_max_left ..
  unfold cost at cmp
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ z] at cmp
  omega

/-- Mixed-row price at any prefix whose live survivors no longer reach the
threshold. The offset is arbitrary and the positive part is taken per row.
The history of the prefix is used solely through the erased-set hypothesis. -/
theorem touch_bound {z : ℤ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hr : 1 ≤ r)
    (sub : X ⊆ liveSet G univ)
    (hi : ∀ y ∈ X, adaptiveScore C G univ y ≤ -r)
    (erased : univ \ P ⊆ X)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    (X.card : ℤ) ≤ energy G univ - energy G P + z * ((univ \ P).card : ℤ) +
      ∑ y ∈ X, max 0 (into (bare G) (liveSet G univ) y + 1 - extraAt G univ y - z) := by
  have cnt := sum_sdiff (f := fun y => if y ∈ X then (1 : ℤ) else 0)
    (liveSet_subset (G := G) (subset_univ P))
  have all : (∑ y ∈ liveSet G univ, if y ∈ X then (1 : ℤ) else 0) = (X.card : ℤ) := by
    rw [sum_ite_mem, inter_eq_right.mpr sub]
    simp
  rw [all] at cnt
  have stay := touched_survivors hi low
  have lost := touched_lost h4 cap hr sub hi erased
  have deleted := price_deleted G z erased
  rw [energy_drop (subset_univ P)]
  omega

#print axioms touch_bound

end
end Erdos151.Adaptive
