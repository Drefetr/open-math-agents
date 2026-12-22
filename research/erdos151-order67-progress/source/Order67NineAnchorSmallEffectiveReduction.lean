import Order67NineAnchorSmallEffectiveBudget
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs
import Order67FourFiveSmallResidueMinimum
import Order67NineAnchorEighteenUniqueCross
import Order67ResidualSixteenCheckedCached

/-! Physical edge caps at effective sum 51 and residue orders seventeen and eighteen. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem nine_anchor_small_budget_physical {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (step : Fin 7) (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = (nineAnchorSmallBudgets step).order)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51)
    (hTwo : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 →
      (nineAnchorSmallBudgets step).twoCost ≤ crossContacts (G := G) I (residue (G := G) I) a)
    (hOne : ∀ a ∈ I, (privateGroup (G := G) I a).card = 1 →
      0 < (ordinaryUnique (G := G) I (residue (G := G) I) a).card →
      (nineAnchorSmallBudgets step).oneUniqueCost ≤ crossContacts (G := G) I (residue (G := G) I) a) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ (nineAnchorSmallBudgets step).edgeCap := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hR : R.card = (nineAnchorSmallBudgets step).order := hOrder
  obtain ⟨hPack, hOrd, hBudget, _, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  change ∀ a ∈ I, nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at hCross
  rw [hR] at hPack hOrd hBudget hCross
  have hLinks : 2 * (nineAnchorSmallBudgets step).order ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hTwoUniques (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) (hq : q a = 2) :
      (nineAnchorSmallBudgets step).order - 10 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have h := nine_anchor_size_two_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    rwa [hOrder] at h
  have hOneUniques (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) (hq : q a = 2) :
      (nineAnchorSmallBudgets step).order - 17 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have h := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    rwa [hOrder] at h
  exact nine_anchor_small_effective_edge_cap step p q s c hSize (by omega) hOrd hLinks hBudget
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha)
    hCross hTwo hOne hTwoUniques hOneUniques

open Classical in
theorem nine_anchor_seventeen_effective_fifty_one_edges_le_42 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 42 := by
  let hApply (step : Fin 7) (hCurrent : (residue (G := G) I).card = (nineAnchorSmallBudgets step).order) :=
    nine_anchor_small_budget_physical step hG hNo14 hI hLocal hSize hCurrent hEff
  have hFirst : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 46 :=
    hApply 0 hOrder (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _)
  have hSecond : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 43 :=
    hApply 1 hOrder (fun a ha hp => nine_anchor_size_two_cross_of_untouched_density
      (k := 15) (floor := 50) (minDeg := 0) (limit := 46) hG hNo14 hI hSize ha hOrder (by decide)
      hFirst hp (fun _ _ => Nat.zero_le _) (fun _ _ => residual_fifteen_edges_ge_50) (by decide))
      (fun _ _ _ _ => Nat.zero_le _)
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMin := nine_anchor_physical_min_degree (I := I) iso
    (four_five_seventeen_min_degree_ge_three_at_43 hB hBc (iso.card_edgeFinset_eq.trans_le hSecond))
  exact hApply 2 hOrder (fun a ha hp => nine_anchor_size_two_cross_of_untouched_density
    (k := 14) (floor := 41) (minDeg := 3) (limit := 43) hG hNo14 hI hSize ha hOrder (by decide) hSecond hp
    hMin (fun _ _ => residual_fourteen_edges_ge_41) (by decide)) (fun _ _ _ _ => Nat.zero_le _)

open Classical in
theorem nine_anchor_eighteen_effective_fifty_one_edges_le_49 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 49 := by
  let hApply (step : Fin 7) (hCurrent : (residue (G := G) I).card = (nineAnchorSmallBudgets step).order) :=
    nine_anchor_small_budget_physical step hG hNo14 hI hLocal hSize hCurrent hEff
  have hFirst : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 56 :=
    hApply 3 hOrder (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _)
  have hSecond : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 52 :=
    hApply 4 hOrder (fun a ha hp => nine_anchor_size_two_cross_of_untouched_density
      (k := 16) (floor := 60) (minDeg := 0) (limit := 56) hG hNo14 hI hSize ha hOrder (by decide)
      hFirst hp (fun _ _ => Nat.zero_le _) (fun _ _ => residual_sixteen_edges_ge_60) (by decide))
      (fun _ _ _ _ => Nat.zero_le _)
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMinTwo := nine_anchor_physical_min_degree (I := I) iso
    (four_five_eighteen_sparse_degree_ge_two hB hBc (iso.card_edgeFinset_eq.trans_le hSecond))
  have hThird : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 50 :=
    hApply 5 hOrder (fun a ha hp => nine_anchor_size_two_cross_of_untouched_density
      (k := 15) (floor := 50) (minDeg := 2) (limit := 52) hG hNo14 hI hSize ha hOrder (by decide)
      hSecond hp hMinTwo (fun _ _ => residual_fifteen_edges_ge_50) (by decide)) (fun _ _ _ _ => Nat.zero_le _)
  have hMinFour := nine_anchor_physical_min_degree (I := I) iso
    (four_five_eighteen_min_degree_ge_four_at_50 hB hBc (iso.card_edgeFinset_eq.trans_le hThird))
  exact hApply 6 hOrder (fun a ha hp => nine_anchor_size_two_cross_of_untouched_density
    (k := 14) (floor := 41) (minDeg := 4) (limit := 50) hG hNo14 hI hSize ha hOrder (by decide)
    hThird hp hMinFour (fun _ _ => residual_fourteen_edges_ge_41) (by decide)) (fun a ha hp hq => by
      obtain ⟨x, hx⟩ := card_pos.mp hq
      exact nine_anchor_eighteen_size_one_unique_cross_pos hG hNo14 hI hSize ha hOrder hThird hMinFour hp hx)

end Erdos151.Order67
