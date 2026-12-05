import Order67FourFiveFourOutsideCut
import Order67FourFiveSparseMiddleMinimumDegree
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs

/-! At effective sum at most 51, an order-21 residue has at most 73 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem twenty_one_fifty_one_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    let c := nineAnchorConditionedCross 21 p q
    (7 * p + q + p % 2 ≤ 10 + c) ∧
    (13 * p + 2 * q ≤ 16 + 2 * max c (max (if p = 1 ∧ q = 2 then 4 else 0) (if p = 2 then 5 else 0))) ∧
    (6 * p + q ≤ 6 + max c (max (if p = 1 then q else 0) (if p = 2 then 6 else 0))) := by
  decide +kernel

private theorem twenty_one_fifty_one_edge_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 23 ≤ ∑ a ∈ I, p a) (hOrd : 42 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 273)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 21 (p a) (q a) ≤ c a)
    (hPair : ∀ a ∈ I, p a = 1 → q a = 2 → 4 ≤ c a)
    (hFive : e ≤ 79 → ∀ a ∈ I, p a = 2 → 5 ≤ c a)
    (hOne : e ≤ 76 → ∀ a ∈ I, p a = 1 → q a ≤ c a)
    (hSix : e ≤ 76 → ∀ a ∈ I, p a = 2 → 6 ≤ c a) : e ≤ 73 := by
  have hAffine (a : V) (ha : a ∈ I) :=
    twenty_one_fifty_one_affine ⟨p a, by have h := (hOccupied a ha).1; omega⟩
      ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hFirst (a : V) (ha : a ∈ I) : 7 * p a + q a + p a % 2 ≤ 10 + c a :=
    (hAffine a ha).1.trans (Nat.add_le_add_left (hCross a ha) _)
  have hSum := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have hParity := sum_congr (rfl : I = I) (fun a _ => (Nat.mod_add_div (p a) 2).symm)
  simp only [sum_add_distrib, ← mul_sum] at hParity
  change (∑ a ∈ I, p a) = (∑ a ∈ I, p a % 2) + 2 * (∑ a ∈ I, p a / 2) at hParity
  have hCap79 : e ≤ 79 := by omega
  have hSecond (a : V) (ha : a ∈ I) : 13 * p a + 2 * q a ≤ 16 + 2 * c a := by
    refine (hAffine a ha).2.1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le (hCross a ha) (max_le ?_ ?_))) _)
    · split
      · exact hPair a ha ‹p a = 1 ∧ q a = 2›.1 ‹p a = 1 ∧ q a = 2›.2
      · exact Nat.zero_le _
    · split
      · exact hFive hCap79 a ha ‹p a = 2›
      · exact Nat.zero_le _
  have hSum' := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum'
  have hCap76 : e ≤ 76 := by omega
  have hThird (a : V) (ha : a ∈ I) : 6 * p a + q a ≤ 6 + c a := by
    refine (hAffine a ha).2.2.trans (Nat.add_le_add_left (max_le (hCross a ha) (max_le ?_ ?_)) _)
    · split
      · exact hOne hCap76 a ha ‹p a = 1›
      · exact Nat.zero_le _
    · split
      · exact hSix hCap76 a ha ‹p a = 2›
      · exact Nat.zero_le _
  have hSum'' := sum_le_sum hThird
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum''
  omega

open Classical in
theorem nine_anchor_twenty_one_effective_fifty_one_edge_cap {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 21)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 73 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change R.card = 21 at hOrder
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [hOrder] at hPack hOrd hBudget
  have hCross21 (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 21 (p a) (q a) ≤ c a := by
    have h := hCross a ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have hFive (hCap : edges ≤ 79) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 5 ≤ c a :=
    nine_anchor_size_two_cross_of_four_outside (k := 17) (floor := 68) (limit := 79)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp (fun _ _ => four_four_seventeen_coarse_floor) (by decide)
  have hPair (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) (hq : q a = 2) : 4 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have hc := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    rw [hOrder] at hc
    exact hc
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMin (hCap : edges ≤ 76) :=
    nine_anchor_physical_min_degree (I := I) iso
      (sparse_twenty_one_min_degree_ge_five hB hBc (iso.card_edgeFinset_eq.trans_le hCap))
  have hSix (hCap : edges ≤ 76) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 16) (floor := 60) (minDeg := 5) (limit := 76)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp (hMin hCap)
      (fun _ _ => residual_sixteen_edges_ge_60) (by decide)
  have hOne (hCap : edges ≤ 76) (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a := by
    have hQ := (hLink a ha).2
    change q a ≤ 2 at hQ
    interval_cases hq : q a
    · exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
      exact nine_anchor_size_one_unique_cross_of_density (k := 16) (floor := 60) (minDeg := 5)
        (limit := 76) hG hNo14 hI hSize ha hOrder hCap hp hx (hMin hCap)
        (fun _ _ => residual_sixteen_edges_ge_60) (by decide)
    · exact (by decide : 2 ≤ 4).trans (hPair a ha hp hq)
  exact twenty_one_fifty_one_edge_budget p q c hSize (by omega) hOrd hBudget hLink hCross21 hPair hFive hOne hSix

end Erdos151.Order67
