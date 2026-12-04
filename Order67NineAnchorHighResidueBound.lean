import Order67NineAnchorTighterOrderBound

/-! The effective-51 budget at residue orders twenty-five and twenty-six. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def privateDeviation (p : Nat) : Nat := if p = 1 then 0 else 1

private theorem high_residue_affine_check : ∀ (order : Fin 2) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 →
      7 * p.val + q.val + privateDeviation p.val ≤
        7 + nineAnchorConditionedCross (25 + order.val) p.val q.val := by decide +kernel

private theorem high_residue_affine {z p q : Nat} (hLow : 25 ≤ z) (hHigh : z ≤ 26)
    (hOcc : p + q ≤ 5) (hQ : q ≤ 2) :
    7 * p + q + privateDeviation p ≤ 7 + nineAnchorConditionedCross z p q := by
  let r : Fin 2 := ⟨z - 25, by omega⟩
  have hz : 25 + r.val = z := by dsimp [r]; omega
  simpa only [hz] using high_residue_affine_check r ⟨p, by omega⟩ ⟨q, by omega⟩ hOcc

open Classical in
theorem nine_anchor_residue_order_le_twenty_four_of_high_density {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51)
    (hDensity25 : ∀ (B : SimpleGraph (Fin 25)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 116 ≤ B.edgeFinset.card)
    (hDensity26 : ∀ (B : SimpleGraph (Fin 26)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 130 ≤ B.edgeFinset.card) :
    (residue (G := G) I).card ≤ 24 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let z := R.card
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let C := ∑ a ∈ I, c a
  let F := ∑ a ∈ I, privateDeviation (p a)
  change z ≤ 24
  by_contra! hLarge
  have hUpper : z ≤ 26 := nine_anchor_residue_order_le_twenty_six hG hNo14 hI hLocal hSize hPack
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + P = 2 * (67 - I.card - z) at hCensus
  rw [hSize] at hCensus
  have hPrivate : 65 ≤ P + 2 * z := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + C ≤ 13 * z at hBudget
  rw [residue_internal_degree_sum] at hBudget
  change 2 * edges + ord + C ≤ 13 * z at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * z ≤ ord + Q at hOrd
  have hPoint (a : Fin 67) (ha : a ∈ I) : 7 * p a + q a + privateDeviation (p a) ≤ 7 + c a := by
    obtain ⟨hOcc, hQ, _⟩ := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    change p a + q a ≤ 5 at hOcc
    change q a ≤ 2 at hQ
    have hCost := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross z (p a) (q a) ≤ c a at hCost
    exact (high_residue_affine (by omega) hUpper hOcc hQ).trans (Nat.add_le_add_left hCost 7)
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  change 7 * P + Q + F ≤ 63 + C at hSum
  have hJoint : 2 * edges + 7 * P + F ≤ 11 * z + 63 := by omega
  by_cases hOrder : z = 25
  · have hDensity : 116 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder hDensity25
    have hDeviation (a : Fin 67) (ha : a ∈ I) : p a ≤ 1 + 4 * privateDeviation (p a) := by
      have hOcc := (nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha).1
      change p a + q a ≤ 5 at hOcc
      unfold privateDeviation
      split <;> omega
    have hTotal := sum_le_sum hDeviation
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize, Nat.mul_one] at hTotal
    change P ≤ 9 + 4 * F at hTotal
    omega
  · have hOrder' : z = 26 := by omega
    have hDensity : 130 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder' hDensity26
    omega

end Erdos151.Order67
