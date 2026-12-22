import Order67TenAnchorExtremeCosts
import Order67TenAnchorLinkCapsProfile
import Order67TenAnchorSizeTwoPairs

/-! Compute every conditioned cross cost from the physical private groups. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem ten_anchor_actual_conditioned_cross {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) :
    ∀ a ∈ I,
      let R := residue (G := G) I
      let q := (ordinaryUnique (G := G) I R a).card
      tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a := by
  classical
  intro a ha
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let q := U.card
  change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a
  have hSizeEq := ten_anchor_private_size_eq hNo14 hI hSize ha
  generalize tenAnchorPrivateSize G I a = p at hSizeEq ⊢
  fin_cases p
  · simp [tenAnchorConditionedCost]
  · by_cases hQzero : q = 0
    · simp [tenAnchorConditionedCost, hQzero]
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card from Nat.pos_of_ne_zero hQzero)
      have hp : (privateGroup (G := G) I a).card = 1 := hSizeEq.symm
      simpa [tenAnchorConditionedCost, hQzero] using ten_anchor_size_one_unique_cross_cost hG hNo14 hI hSize ha hp hx
  · have hp : (privateGroup (G := G) I a).card = 2 := hSizeEq.symm
    have hQ : q ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    interval_cases hQa : q
    · simpa [tenAnchorConditionedCost] using ten_anchor_size_two_baseline_cross_cost hG hNo14 hI hSize ha hp
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card from by change 0 < q; omega)
      simpa [tenAnchorConditionedCost] using ten_anchor_size_two_unique_cross_cost hG hNo14 hI hSize ha hp hx
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < U.card from by change 1 < q; omega)
      simpa [tenAnchorConditionedCost] using ten_anchor_size_two_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha hp hx hy hxy
  · have hp : (privateGroup (G := G) I a).card = 3 := hSizeEq.symm
    simpa [tenAnchorConditionedCost, q, U] using ten_anchor_size_three_cross_cost hG hNo14 hI hSize ha hp
  · have hp : (privateGroup (G := G) I a).card = 4 := hSizeEq.symm
    simpa [tenAnchorConditionedCost] using ten_anchor_size_four_cross_cost hG hNo14 hI hSize ha hp

open Classical in
/-- From a physical order-67 graph, the only remaining input to the
arithmetic profile theorem is the density of its residue. -/
theorem ten_anchor_actual_profiles_at_most_of_residue_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 62)
    (hEdges : tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62 ∧
      TenAnchorTightProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
        (c 0) (c 1) (c 2) (c 3) (c 4) :=
  ten_anchor_actual_profiles_at_most_of_bounds hG hNo14 hI hLocal hSize hPack hEdges
    (ten_anchor_actual_conditioned_links hG hNo14 hI hLocal hSize)
    (ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize)

open Classical in
theorem ten_anchor_actual_profiles_of_residue_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62)
    (hEdges : tenAnchorCatalogueFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    TenAnchorTightProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
      (c 0) (c 1) (c 2) (c 3) (c 4) :=
  (ten_anchor_actual_profiles_at_most_of_residue_density hG hNo14 hI hLocal hSize hPack.le
    ((ten_anchor_profile_floor_le_catalogue _).trans hEdges)).2

end Erdos151.Order67
