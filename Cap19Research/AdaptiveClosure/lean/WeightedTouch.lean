import Touch

/-!
Count the minimum number of contacts needed to move below a given threshold.
A marked contact changes the score by three and a bare contact by two. Lost
vertices pay this many units from their original excess, so this refinement
uses the same energy identity as the binary untouched-vertex test.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private transpose_bare from Touch
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {P X : Finset (Fin n)} {r : ℤ}

/-- Number of contacts needed to pass strictly below the initial score
threshold, allowing the largest possible decrease of three per contact. -/
def rawWeight (C : ℕ) (G : SimpleGraph (Fin n)) (r : ℤ) (y : Fin n) : ℤ :=
  max 0 ((-adaptiveScore C G univ y - r + 3) / 3)

theorem weight_pos {y : Fin n} (hi : adaptiveScore C G univ y ≤ -r) :
    1 ≤ rawWeight C G r y := by
  unfold rawWeight
  omega

/-- At signed thresholds cap the nominal contact count by the excess
that can pay for losing this vertex. At positive thresholds the cap is idle. -/
def weight (C : ℕ) (G : SimpleGraph (Fin n)) (r : ℤ) (y : Fin n) : ℤ :=
  min (rawWeight C G r y) (max 0 (extraAt G univ y))

theorem weight_eq_raw (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {y : Fin n} (hy : y ∈ liveSet G univ) (hr : 1 ≤ r) :
    weight C G r y = rawWeight C G r y := by
  have lim := (deficit_bounds h4 cap hy).2
  unfold weight rawWeight adaptiveScore gapAt shortfall
  omega

private theorem weighted_survivors
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    (∑ y ∈ liveSet G P, weight C G r y) ≤
      cutMass (markedGraph G) (liveSet G P) (liveSet G univ \ liveSet G P) +
      ∑ y ∈ univ \ P, into (bare G) (liveSet G univ) y := by
  apply le_trans _ (add_le_add_right (transpose_bare G P) _)
  unfold cutMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  have im := into_nonneg (markedGraph G) (liveSet G univ \ liveSet G P) y
  have ib := into_nonneg (bare G) (univ \ P) y
  have curr := low y hy
  have decomp (F : SimpleGraph (Fin n)) {U V : Finset (Fin n)} (h : U ⊆ V) :
      into F (V \ U) y + into F U y = into F V y := sum_sdiff h
  have hm := decomp (markedGraph G) (liveSet_subset (G := G) (subset_univ P))
  have hb := decomp (bare G) (subset_univ P)
  refine le_trans (min_le_left ..) ?_
  unfold rawWeight
  unfold adaptiveScore gapAt shortfall deficit extraAt at curr ⊢
  omega

private theorem weighted_lost (h4 : G.CliqueFree 4) (cap : graphCap G C) (r : ℤ)
    (erased : univ \ P ⊆ liveSet G univ) :
    (∑ y ∈ liveSet G univ \ liveSet G P, weight C G r y) +
      (∑ y ∈ univ \ P, extraAt G univ y) ≤
      lostWeight G P univ + ∑ y ∈ univ \ P, weight C G r y := by
  have inLost : univ \ P ⊆ liveSet G univ \ liveSet G P := by
    intro y hy
    exact mem_sdiff.mpr ⟨erased hy, fun h => (mem_sdiff.mp hy).2 (mem_filter.mp h).1⟩
  have compare :
      (∑ y ∈ univ \ P, (extraAt G univ y - weight C G r y)) ≤
      ∑ y ∈ liveSet G univ \ liveSet G P, (extraAt G univ y - weight C G r y) := by
    apply sum_le_sum_of_subset_of_nonneg inLost
    intro y hy _
    have ep := (deficit_bounds h4 cap (mem_sdiff.mp hy).1).1
    unfold weight
    omega
  rw [sum_sub_distrib, sum_sub_distrib] at compare
  unfold lostWeight
  unfold extraAt at *
  omega

private theorem weighted_deleted (C : ℕ) (G : SimpleGraph (Fin n)) (r z : ℤ)
    (erased : univ \ P ⊆ X) :
    (∑ y ∈ univ \ P, into (bare G) (liveSet G univ) y) +
      (∑ y ∈ univ \ P, weight C G r y) - (∑ y ∈ univ \ P, extraAt G univ y) ≤
      z * ((univ \ P).card : ℤ) +
      ∑ y ∈ X, max 0 (into (bare G) (liveSet G univ) y + weight C G r y - extraAt G univ y - z) := by
  let cost (y) := into (bare G) (liveSet G univ) y + weight C G r y - extraAt G univ y - z
  have cmp : (∑ y ∈ univ \ P, cost y) ≤ ∑ y ∈ X, max 0 (cost y) := by
    refine le_trans (sum_le_sum fun y _ => le_max_right 0 (cost y)) ?_
    exact sum_le_sum_of_subset_of_nonneg erased fun y _ _ => le_max_left ..
  unfold cost at cmp
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_comm _ z] at cmp
  omega

/-- Weighted form of the mixed-row test. The same proof even bounds all
initial weights on the left. We restrict to the high set to keep the
interface identical to the original threshold argument. -/
theorem weighted_touch_bound {z : ℤ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sub : X ⊆ liveSet G univ)
    (_hi : ∀ y ∈ X, adaptiveScore C G univ y ≤ -r)
    (erased : univ \ P ⊆ X)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    (∑ y ∈ X, weight C G r y) ≤ energy G univ - energy G P + z * ((univ \ P).card : ℤ) +
      ∑ y ∈ X, max 0 (into (bare G) (liveSet G univ) y + weight C G r y - extraAt G univ y - z) := by
  have cnt := sum_sdiff (f := weight C G r) (liveSet_subset (G := G) (subset_univ P))
  have part : (∑ y ∈ X, weight C G r y) ≤ ∑ y ∈ liveSet G univ, weight C G r y :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_min (le_max_left ..) (le_max_left ..)
  have stay := weighted_survivors low
  have lost := weighted_lost h4 cap r (erased.trans sub)
  have deleted := weighted_deleted C G r z erased
  rw [energy_drop (subset_univ P)]
  omega

#print axioms weighted_touch_bound

end
end Erdos151.Adaptive
