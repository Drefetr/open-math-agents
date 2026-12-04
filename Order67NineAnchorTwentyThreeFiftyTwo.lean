import Order67FourFiveOutsideCut
import Order67FourFiveTwentyThreeSparseDegree
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs
import Order67NineAnchorTwentyThree
import Order67NineAnchorTwentyThreeFiftyTwoBudget

/-! A twenty-three-vertex residue forces effective bare-contact sum at least 52. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_three_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 23) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 23 at hOrder
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  have hPack : 19 ≤ ∑ a ∈ I, p a := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  rw [hOrder] at hOrd
  have hLink (a : Fin 67) (ha : a ∈ I) : p a + q a ≤ 5 ∧ q a ≤ 2 := by
    have h := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    exact ⟨h.1, h.2.1⟩
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 23 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have hOne (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a := by
    have hq := (hLink a ha).2
    interval_cases h : q a
    · exact Nat.zero_le _
    · have hc := hCross a ha
      rw [hp, h] at hc
      exact (show 1 ≤ nineAnchorConditionedCross 23 1 1 by decide).trans hc
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
      have hc := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
      rw [hOrder] at hc
      exact (show 2 ≤ 23 - 17 by decide).trans hc
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hSeven (hLimit : edges ≤ 95) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 7 ≤ c a := by
    have hMin := nine_anchor_physical_min_degree (I := I) iso
      (sparse_twenty_three_min_degree_ge_six hB hBc (iso.card_edgeFinset_eq.trans_le hLimit))
    exact nine_anchor_size_two_cross_of_pair_cut (k := 17) (floor := 68) (d := 6) (limit := 95)
      hG hNo14 hI hSize ha hOrder hLimit hp (by decide) hMin
      (fun _ _ => four_four_seventeen_coarse_floor) (by decide)
  have hEight (hLimit : edges ≤ 93) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 8 ≤ c a := by
    have hMin := nine_anchor_physical_min_degree (I := I) iso
      (sparse_twenty_three_min_degree_ge_seven hB hBc (iso.card_edgeFinset_eq.trans_le hLimit))
    exact nine_anchor_size_two_cross_of_pair_cut (k := 16) (floor := 60) (d := 7) (limit := 93)
      hG hNo14 hI hSize ha hOrder hLimit hp (by decide) hMin
      (fun _ _ => residual_sixteen_edges_ge_60) (by decide)
  have hCap := nine_anchor_twenty_three_fifty_one_budget p q c hSize hPack hOrd hBudget hLink hCross
    hOne hSeven hEight
  have hFloor := residual_twenty_three_edges_ge_93 hB hBc
  rw [iso.card_edgeFinset_eq] at hFloor
  change 93 ≤ edges at hFloor
  omega

end Erdos151.Order67
