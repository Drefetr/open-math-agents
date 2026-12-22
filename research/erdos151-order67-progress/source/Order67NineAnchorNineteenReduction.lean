import Order67FourFiveNineteenRoot
import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorLinkCaps
import Order67NineAnchorNineteenBudget
import Order67NineAnchorNineteenCross
import Order67NineAnchorUntouchedDensity

/-! The capped nineteen-vertex graph problem for local nine-sets. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_actual_nineteen_edge_cap_and_floor {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 19)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    let edges := (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card
    edges ≤ 61 ∧ 51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  change R.card = 19 at hOrder
  rw [hSize, hOrder] at hCensus
  have hPack : 27 ≤ ∑ a ∈ I, p a := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 247 at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  rw [hOrder] at hOrd
  have hLinks : 38 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a) := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hOccupied (a : Fin 67) (ha : a ∈ I) :
      p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a) :=
    nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 19 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have hMin (hLimit : edges ≤ 58) (x : Fin 67) (hx : x ∈ R) : 5 ≤ (R.filter (G.Adj x)).card := by
    obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
    have hEdges : B.edgeFinset.card ≤ 58 := iso.card_edgeFinset_eq.trans_le hLimit
    obtain ⟨y, hy⟩ := iso.surjective ⟨x, hx⟩
    have h := four_five_nineteen_sparse_min_degree hB hBc hEdges y
    rw [← iso.degree_eq y, hy, induced_degree_eq_card_filter] at h
    exact h
  have hFour (hLimit : edges ≤ 58) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 4 ≤ c a := by
    exact (show 4 ≤ 5 by decide).trans
      (nine_anchor_nineteen_two_private_cross_at_least_five hG hNo14 hI hSize ha hOrder hLimit hp (hMin hLimit))
  have h := nine_anchor_nineteen_edge_caps p q c hSize hPack hOrd hBudget
    (fun a ha => ⟨(hOccupied a ha).1, (hOccupied a ha).2.1⟩) hCross
    (fun hLimit _ ha hp => nine_anchor_nineteen_two_private_cross_at_least_three
      hG hNo14 hI hSize ha hOrder (hLimit.trans (by decide)) hp) hFour
  refine ⟨h.1, ?_⟩
  by_contra! hSmall
  have hp : 28 ≤ ∑ a ∈ I, p a := by omega
  have hLimit := h.2 hp
  have hFloor : 56 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_nineteen_edges_ge_56)
  apply nine_anchor_nineteen_effective_fifty_absurd p q s c hSize hp hOrd hLinks hBudget hFloor hOccupied hCross
  intro a ha hTwo
  exact nine_anchor_size_two_cross_of_untouched_density (k := 14) (floor := 41) (minDeg := 5) (limit := 56)
    hG hNo14 hI hSize ha hOrder (by decide) hLimit hTwo (hMin (hLimit.trans (by decide)))
    (fun _ _ => residual_fourteen_edges_ge_41) (by decide)

open Classical in
theorem nine_anchor_nineteen_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 19) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hFloor := (nine_anchor_actual_nineteen_edge_cap_and_floor hG hNo14 hI hLocal hSize hOrder (by omega)).2
  omega

end Erdos151.Order67
