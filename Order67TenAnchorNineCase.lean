import Order67TenAnchorLinkCaps
import Order67TenAnchorNineCosts
import Order67TenAnchorPhysicalCounts

/-! Exclude the nine-vertex ten-anchor profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_profile_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 8) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun n : Nat => if n = 4 then 11 else if n = 2 then 1 else 0
  let uniqueCap := fun n : Nat => if n = 4 then 0 else 2
  change R.card = 9 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 9 at hEdges
  change c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 8 at hCounts
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  have hC (a : Fin 67) (ha : a ∈ I) : base (p a) ≤ cross a := by
    by_cases h4 : p a = 4
    · simpa [base, h4] using ten_anchor_nine_saturated_cross_cost hG hNo14 hI hSize ha hR hEdges h4
    by_cases h2 : p a = 2
    · have hc := ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha h2
      change R.card - 8 ≤ cross a at hc
      simpa [base, h4, h2, hR] using hc
    · simp [base, h4, h2]
  have hQ (a : Fin 67) (ha : a ∈ I) : q a ≤ uniqueCap (p a) := by
    by_cases h4 : p a = 4
    · have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha
        (empty_subset _) (by simp [SimpleGraph.isIndepSet_iff])
      change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
      simp [h4] at h
      simpa [uniqueCap, h4] using h
    · simpa [uniqueCap, h4] using ten_anchor_unique_le_two hG hLocal ha
  obtain ⟨h0, h1, h2, h3, h4⟩ := hCounts
  have hBase : (∑ a ∈ I, base (p a)) = 89 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4 = 89
    simp [base, h0, h1, h2, h3, h4]
  have hUnique : (∑ a ∈ I, uniqueCap (p a)) = 4 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize uniqueCap]
    change uniqueCap 0 * c 0 + uniqueCap 1 * c 1 + uniqueCap 2 * c 2 + uniqueCap 3 * c 3 + uniqueCap 4 * c 4 = 4
    simp [uniqueCap, h0, h1, h2, h3, h4]
  have hCross := sum_le_sum hC
  have hU := sum_le_sum hQ
  rw [hBase] at hCross
  rw [hUnique] at hU
  omega

end Erdos151.Order67
