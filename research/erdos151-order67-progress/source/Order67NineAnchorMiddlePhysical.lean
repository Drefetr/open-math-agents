import Order67NineAnchorLinkCaps
import Order67NineAnchorMiddleBudget
import Order67NineAnchorUntouchedDensity
import Order67NineAnchorDensityTwentyNine

/-! Apply the strengthened arithmetic budgets to an actual nine-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_middle_budget_inputs_of_cap {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {effectiveLimit : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ effectiveLimit) :
    let R := residue (G := G) I
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let p (a : Fin 67) := (privateGroup (G := G) I a).card
    let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
    let c (a : Fin 67) := crossContacts (G := G) I R a
    let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
    (116 ≤ effectiveLimit + (∑ a ∈ I, p a) + 2 * z) ∧ (2 * z ≤ ord + ∑ a ∈ I, q a) ∧
    (2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z) ∧
    (∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2) ∧
    (∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a) := by
  dsimp only
  have hCensus := local_anchor_packing_census (G := G) I
  rw [hSize] at hCensus
  have hSizeBound : (residue (G := G) I).card ≤ 58 := by
    have h := card_le_card (show residue (G := G) I ⊆ univ \ I from
      fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_residue.mp hx).1⟩)
    rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSize] at h
  refine ⟨by omega, (ordinary_residue_contacts hLocal).2, ?_, ?_, ?_⟩
  · have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
      simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
    have h := residue_degree_budget_counting (I := I) hDegree
    dsimp only at h
    rw [residue_internal_degree_sum] at h
    exact h
  · intro a ha
    have h := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    exact ⟨h.1, h.2.1⟩
  · intro a ha
    exact nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha

open Classical in
theorem nine_anchor_middle_budget_inputs {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50) :
    let R := residue (G := G) I
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let p (a : Fin 67) := (privateGroup (G := G) I a).card
    let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
    let c (a : Fin 67) := crossContacts (G := G) I R a
    let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
    (66 ≤ (∑ a ∈ I, p a) + 2 * z) ∧ (2 * z ≤ ord + ∑ a ∈ I, q a) ∧
    (2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z) ∧
    (∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2) ∧
    (∀ a ∈ I, nineAnchorConditionedCross z (p a) (q a) ≤ c a) := by
  dsimp only
  obtain ⟨hPack, hRest⟩ := nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change 116 ≤ 50 + (∑ a ∈ I, (privateGroup (G := G) I a).card) +
    2 * (residue (G := G) I).card at hPack
  exact ⟨by omega, hRest⟩

open Classical in
theorem nine_anchor_physical_min_degree {n d : Nat} {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {B : SimpleGraph (Fin n)} [DecidableRel B.Adj]
    (iso : B ≃g G.induce (residue (G := G) I : Set (Fin 67)))
    (hMin : ∀ y : Fin n, d ≤ B.degree y) :
    ∀ x ∈ residue (G := G) I, d ≤ ((residue (G := G) I).filter (G.Adj x)).card := by
  intro x hx
  obtain ⟨y, hy⟩ := iso.surjective ⟨x, hx⟩
  have h := hMin y
  rwa [← iso.degree_eq y, hy, induced_degree_eq_card_filter] at h

end Erdos151.Order67
