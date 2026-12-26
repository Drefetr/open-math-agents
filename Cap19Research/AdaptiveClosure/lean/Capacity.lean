import Prefix19

/-!
Capacity of the live set at one stage of an adaptive walk.
If every score is at most r, every live vertex still has its bare
neighbours outside the original support. This bounds its current
excess by an integer computed entirely from its initial row.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k l : ℕ} {β r z : ℤ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {x : Fin n}

/-- Upper bound on excess under the hypothesis that the maximum score is r or less. -/
def liveCapacity (C : ℕ) (G : SimpleGraph (Fin n)) (r : ℤ) (y : Fin n) : ℤ :=
  min (extraAt G univ y)
    ((r + 2*((C:ℤ)-8-into (bare G) (univ \ liveSet G univ) y)) / 3)

/-- Price the largest s-i positive capacities. Any nonnegative z works.
At a marginal capacity the price is the sum of those entries. -/
def capacityPrice (C : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ) (r z : ℤ) : ℤ :=
  ((supportSize G - i : ℕ) : ℤ) * z +
    ∑ y ∈ liveSet G univ, max 0 (liveCapacity C G r y - z)

/-- Either too few rows could be live, or their total excess could not
fund the remaining trace. Testing at r-1 forces a maximum score at least r. -/
def CapacityCut (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k i : ℕ) (r : ℤ) : Prop :=
  ((liveSet G univ).filter fun y => 0 ≤ liveCapacity C G (r-1) y).card < q+(k-i) ∨
  ∃ z : ℤ, 0 ≤ z ∧ capacityPrice C G i (r-1) z < β+8*((k-i:ℕ):ℤ)

theorem liveCapacity_bound
    (outside : univ \ liveSet G univ ⊆ P)
    (low : -r ≤ adaptiveScore C G P x) :
    extraAt G P x ≤ liveCapacity C G r x := by
  have bareBound := into_mono (bare G) outside x
  have markedBound := into_mono (markedGraph G)
    (liveSet_subset (G := G) (subset_univ P)) x
  unfold liveCapacity
  unfold adaptiveScore gapAt shortfall deficit extraAt at *
  omega

theorem energy_le_capacityPrice
    (erased : univ \ P ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G P, -r ≤ adaptiveScore C G P y)
    (hz : 0 ≤ z) :
    energy G P ≤ capacityPrice C G (univ \ P).card r z := by
  have outside : univ \ liveSet G univ ⊆ P := by
    intro y hy
    by_contra miss
    exact (mem_sdiff.mp hy).2 (erased (mem_sdiff.mpr ⟨mem_univ _,miss⟩))
  have sub := liveSet_subset (G := G) (subset_univ P)
  have inc : liveSet G P ⊆ liveSet G univ \ (univ \ P) := by
    intro y hy
    exact mem_sdiff.mpr ⟨sub hy,fun h => (mem_sdiff.mp h).2 (mem_filter.mp hy).1⟩
  have size := card_le_card inc
  rw [card_sdiff_of_subset erased,root_live] at size
  change (liveSet G P).card ≤ supportSize G - (univ \ P).card at size
  unfold capacityPrice
  rw [energy_sum]
  calc
    _ ≤ ∑ y ∈ liveSet G P, (z + max 0 (liveCapacity C G r y - z)) := by
      refine sum_le_sum fun y hy => ?_
      have est := liveCapacity_bound outside (low y hy)
      unfold extraAt at est
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size) hz)
        (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)

/-- The count and energy tests are local to the actual remaining trace.
No hypothesis on which active vertices were erased is needed. -/
theorem CapacityCut.score
    (test : CapacityCut C q β G k (univ \ P).card r)
    (h4 : G.CliqueFree 4) (hb : 8 ≤ β) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G P l) (card : (univ \ P).card + l = k)
    (erased : univ \ P ⊆ liveSet G univ)
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) :
    adaptiveScore C G P x ≤ -r := by
  by_contra! missed
  have low (y) (hy : y ∈ liveSet G P) : -(r-1) ≤ adaptiveScore C G P y :=
    le_trans (by omega) (least y hy)
  obtain ⟨count,amount⟩ := tr.floors h4 hb fl
  unfold CapacityCut at test
  rw [show k - (univ \ P).card = l by omega] at test
  rcases test with few | ⟨z,hz,poor⟩
  · have outside : univ \ liveSet G univ ⊆ P := by
      intro y hy
      by_contra miss
      exact (mem_sdiff.mp hy).2 (erased (mem_sdiff.mpr ⟨mem_univ _,miss⟩))
    apply (not_le_of_gt few) (count.trans (card_le_card ?_))
    intro y hy
    exact mem_filter.mpr ⟨liveSet_subset (subset_univ P) hy,
      (live_weight_nonneg h4 hy).trans (liveCapacity_bound outside (low y hy))⟩
  · exact (not_le_of_gt poor) (amount.trans (energy_le_capacityPrice erased low hz))

#print axioms energy_le_capacityPrice
#print axioms CapacityCut.score
end
end Erdos151.Adaptive
