import Capacity
import WeightedTouch

/-!
Unpriced energy bounds at the first prefix below a score threshold.
The sums run over all initially active rows except the actual erasures.
Rows that ceased to be live without being erased stay in these sums.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private weighted_survivors weighted_lost from WeightedTouch
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {r : ℤ}

theorem capacity_prefix
    (erased : univ \ P ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    energy G P ≤ ∑ y ∈ liveSet G univ \ (univ \ P), max 0 (liveCapacity C G (r-1) y) := by
  have outside : univ \ liveSet G univ ⊆ P := by
    intro y hy
    by_contra miss
    exact (mem_sdiff.mp hy).2 (erased (mem_sdiff.mpr ⟨mem_univ _,miss⟩))
  have inc : liveSet G P ⊆ liveSet G univ \ (univ \ P) := by
    intro y hy
    exact mem_sdiff.mpr ⟨liveSet_subset (subset_univ P) hy,
      fun h => (mem_sdiff.mp h).2 (mem_filter.mp hy).1⟩
  rw [energy_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_left ..))
  apply sum_le_sum
  intro y hy
  have bound : -(r-1) ≤ adaptiveScore C G P y := by have := low y hy; omega
  exact (liveCapacity_bound outside bound).trans (le_max_right ..)

theorem touch_prefix (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (erased : univ \ P ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    energy G P ≤
      (∑ y ∈ liveSet G univ \ (univ \ P), (extraAt G univ y - weight C G r y)) +
      ∑ x ∈ univ \ P, into (bare G) (liveSet G univ) x := by
  have orig : energy G univ = ∑ y ∈ liveSet G univ, extraAt G univ y := energy_sum
  have stay := weighted_survivors low
  have lost := weighted_lost h4 cap r erased
  have rows := sum_sdiff (f := weight C G r) (liveSet_subset (G := G) (subset_univ P))
  have prefixEnergy := sum_sdiff (f := extraAt G univ) erased
  have prefixWeight := sum_sdiff (f := weight C G r) erased
  have drop := energy_drop (G := G) (subset_univ P)
  rw [sum_sub_distrib]
  omega

#print axioms capacity_prefix
#print axioms touch_prefix
end
end Erdos151.Adaptive
