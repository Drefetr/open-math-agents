import Order67NineAnchorHighResidueBound

/-! The density needed to rule out effective sum fifty at residue orders 23 and 24. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem high_effective_fifty_affine : ∀ (r : Fin 2) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 → 7 * p.val + q.val ≤ 8 - r.val +
      nineAnchorConditionedCross (23 + r.val) p.val q.val := by
  decide +kernel

open Classical in
theorem nine_anchor_high_effective_ge_51_of_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hLow : 23 ≤ (residue (G := G) I).card) (hHigh : (residue (G := G) I).card ≤ 24)
    (hDensity : (if (residue (G := G) I).card = 23 then 93 else 101) ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let R := residue (G := G) I
  let z := R.card
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let C := ∑ a ∈ I, c a
  change 23 ≤ z at hLow
  change z ≤ 24 at hHigh
  change (if z = 23 then 93 else 101) ≤ e at hDensity
  by_contra! hSmall
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + P = 2 * (67 - I.card - z) at hCensus
  rw [hSize] at hCensus
  have hPack : 66 ≤ P + 2 * z := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + C ≤ 13 * z at hBudget
  rw [residue_internal_degree_sum] at hBudget
  change 2 * e + ord + C ≤ 13 * z at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * z ≤ ord + Q at hOrd
  let r : Fin 2 := ⟨z - 23, by omega⟩
  have hr : 23 + r.val = z := by dsimp [r]; omega
  have hPoint (a : Fin 67) (ha : a ∈ I) : 7 * p a + q a ≤ 8 - r.val + c a := by
    obtain ⟨hOcc, hQ, _⟩ := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    change p a + q a ≤ 5 at hOcc
    change q a ≤ 2 at hQ
    have hAffine := high_effective_fifty_affine r ⟨p a, by omega⟩ ⟨q a, by omega⟩ hOcc
    change 7 * p a + q a ≤ 8 - r.val + nineAnchorConditionedCross (23 + r.val) (p a) (q a) at hAffine
    rw [hr] at hAffine
    exact hAffine.trans (Nat.add_le_add_left (nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha) _)
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  change 7 * P + Q ≤ 9 * (8 - r.val) + C at hSum
  by_cases hOrder : z = 23
  · rw [if_pos hOrder] at hDensity
    have hr0 : r.val = 0 := by omega
    rw [hr0] at hSum
    omega
  · rw [if_neg hOrder] at hDensity
    have hr1 : r.val = 1 := by omega
    rw [hr1] at hSum
    omega

end Erdos151.Order67
