import Order67TenAnchorCrossProfile
import Order67TenAnchorOrderTen

/-! Exclude the two ten-vertex ten-anchor residual profiles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_order_ten_profiles_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 10)
    (hEdgeLower : 14 ≤ (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hEdgeUpper : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 15)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨ (privateGroup (G := G) I a).card = 4)
    (hTwo : (I.filter fun a => (privateGroup (G := G) I a).card = 2).card = 4) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cost := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 10 at hR
  change 14 ≤ edges at hEdgeLower
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cost a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR] at hBudget
  change 2 * edges + ordinary + (∑ a ∈ I, cost a) ≤ 130 at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  have hCost (a : Fin 67) (ha : a ∈ I) : (if p a = 2 then 3 else 12) + q a ≤ cost a := by
    rcases hGroups a ha with hp | hp
    · change p a = 2 at hp
      rw [hp, if_pos rfl]
      have hBound : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
      interval_cases hq : q a
      · simpa using ten_anchor_size_two_small_residue_cross_cost hG hNo14 hI hSize ha hp hR hEdgeUpper
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
        have h := ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha hp hx
        change R.card - 6 ≤ cost a at h
        simpa [hR] using h
      · obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < q a by omega)
        have h := ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha hp hx hy hne
        change R.card - 5 ≤ cost a at h
        simpa [hR] using h
    · change p a = 4 at hp
      have hq := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
        (by simp [SimpleGraph.isIndepSet_iff])
      change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hq
      have hZero : q a = 0 := by simp [hp] at hq; omega
      have h := ten_anchor_size_four_cross_cost hG hNo14 hI hSize ha hp
      change max R.card (2 * R.card - 8) ≤ cost a at h
      simpa [hp, hZero, hR] using h
  have hOther : (I.filter fun a => p a ≠ 2).card = 6 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 2)
    change (I.filter fun a => p a = 2).card = 4 at hTwo
    rw [hTwo, hSize] at h
    change 4 + (I.filter fun a => p a ≠ 2).card = 10 at h
    omega
  have hTotal := sum_le_sum hCost
  rw [sum_add_distrib, sum_ite, sum_const, sum_const, hTwo, hOther] at hTotal
  simp only [smul_eq_mul] at hTotal
  omega

end Erdos151.Order67
