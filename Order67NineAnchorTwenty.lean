import Order67FourFiveTwentyRoot
import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorLinkCaps
import Order67NineAnchorTwentyBudget
import Order67NineAnchorUntouchedDensity
import Order67NineAnchorMiddlePhysical
import Order67ResidualFifteenFortyNineTripleCertificate

/-! Effective sum fifty is impossible for a nine-anchor residue of order twenty. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_actual_twenty_edge_cap_of_fifteen_density {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 20)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50)
    (hFifteen : ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      50 ≤ B.edgeFinset.card) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 64 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 20 at hOrder
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  have hPack : 26 ≤ ∑ a ∈ I, p a := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 260 at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  rw [hOrder] at hOrd
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 20 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hToPhysical {d : Nat} (hMin : ∀ y : Fin 20, d ≤ B.degree y) (x : Fin 67) (hx : x ∈ R) :
      d ≤ (R.filter (G.Adj x)).card := by
    obtain ⟨y, hy⟩ := iso.surjective ⟨x, hx⟩
    have h := hMin y
    rw [← iso.degree_eq y, hy, induced_degree_eq_card_filter] at h
    exact h
  have hFour (hLimit : edges ≤ 68) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 4 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 17) (floor := 68) (minDeg := 2) (limit := 68)
      hG hNo14 hI hSize ha hOrder (by decide) hLimit hp
      (hToPhysical (four_five_twenty_degree_ge_two hB hBc)) (fun _ _ => four_four_seventeen_coarse_floor)
      (by decide)
  have hSix (hLimit : edges ≤ 66) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 15) (floor := 50) (minDeg := 5) (limit := 66)
      hG hNo14 hI hSize ha hOrder (by decide) hLimit hp
      (hToPhysical (four_five_twenty_sparse_degree_ge_five hB hBc (iso.card_edgeFinset_eq.trans_le hLimit)))
      hFifteen (by decide)
  exact nine_anchor_twenty_edge_cap p q c hSize hPack hOrd hBudget (fun _ ha => by
    have h := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    exact ⟨h.1, h.2.1⟩) hCross hFour hSix

open Classical in
theorem nine_anchor_twenty_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 20) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50 := by omega
  have hCap := nine_anchor_actual_twenty_edge_cap_of_fifteen_density hG hNo14 hI hLocal hSize hOrder hEff
    (fun _ _ => residual_fifteen_edges_ge_50)
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMin := nine_anchor_physical_min_degree (I := I) iso
    (four_five_twenty_sparse_min_degree hB hBc (iso.card_edgeFinset_eq.trans_le hCap))
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  have hOne (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a := by
    by_cases hq : q a = 0
    · simp [hq]
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hq)
    have hc := nine_anchor_size_one_unique_cross_of_density (k := 14) (floor := 41)
      (minDeg := 6) (limit := 64) hG hNo14 hI hSize ha hOrder hCap hp hx hMin
      (fun _ _ => residual_fourteen_edges_ge_41) (by decide)
    have hq2 := (nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha).2.1
    exact hq2.trans hc
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 15) (floor := 50) (minDeg := 6) (limit := 64)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp hMin
      (fun _ _ => residual_fifteen_edges_ge_50) (by decide)
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ := nine_anchor_middle_budget_inputs hG hNo14 hI hLocal hSize hEff
  have hTight := nine_anchor_middle_strengthened_budget p q c hSize
    (show 20 ≤ R.card ∧ R.card ≤ 22 by change R.card = 20 at hOrder; omega)
    hPack hOrd hBudget hLink hCross hOne hTwo
  have hFloor := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_edges_ge_63)
  change R.card = 20 at hOrder
  rw [if_pos hOrder] at hTight
  omega

end Erdos151.Order67
