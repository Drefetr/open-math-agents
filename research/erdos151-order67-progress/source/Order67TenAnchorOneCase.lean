import Order67TenAnchorLinkCaps
import Order67TenAnchorOneUntouched

/-! Exclude the tight twelve-vertex profile with one size-one private group. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_tight_size_one_profile_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hOther : ∀ j ∈ I.erase a, (privateGroup (G := G) I j).card = 3) : False := by
  classical
  let R := residue (G := G) I
  let q := fun j => (ordinaryUnique (G := G) I R j).card
  let cost := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let J := I.erase a
  change R.card = 12 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 26 at hEdges
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ j ∈ I, cost j) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ j ∈ I, q j at hOrdinary
  rw [hR] at hOrdinary
  have hEach (j : Fin 67) (hj : j ∈ J) : 9 + q j ≤ cost j := by
    have hjI := mem_of_mem_erase hj
    have hThree := hOther j hj
    have hQ := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize hjI (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + (privateGroup (G := G) I j).card + q j ≤ 4 at hQ
    rw [card_empty, zero_add, hThree] at hQ
    have hC := ten_anchor_size_three_cross_cost hG hNo14 hI hSize hjI hThree
    change R.card - (if q j = 0 then 3 else 2) ≤ cost j at hC
    rw [hR] at hC
    split at hC <;> omega
  have hJ : J.card = 9 := by simp [J, card_erase_of_mem ha, hSize]
  have hC := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hJ] at hC
  have hSplitQ : (∑ j ∈ J, q j) + q a = ∑ j ∈ I, q j := sum_erase_add _ _ ha
  have hSplitC : (∑ j ∈ J, cost j) + cost a = ∑ j ∈ I, cost j := sum_erase_add _ _ ha
  have hNeeded : cost a + 1 ≤ q a := by omega
  have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hCOne : cost a ≤ 1 := by omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
  obtain ⟨_, _, hCostEq⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCOne hx
  change cost a = 1 at hCostEq
  obtain ⟨u, hu, v, hv, hneq⟩ := one_lt_card.mp (show 1 < q a by omega)
  exact ten_anchor_size_one_two_uniques_tight_cost_absurd hG hNo14 hI hLocal hSize ha hR hEdges hOne hCOne hu hv hneq

end Erdos151.Order67
