import Order67FourFiveTwentyFourVerifiedDensity
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs

/-! At order 24, effective sum at most 51 leaves two edge counts. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem twenty_four_fifty_one_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    let cost := max (nineAnchorConditionedCross 24 p q) (if p = 1 ∧ q = 2 then 7 else 0)
    (7 * p + q ≤ 7 + cost) ∧
      (7 + cost ≤ 7 * p + q → (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 0) ∨ (p = 4 ∧ q ≤ 1)) := by
  decide +kernel

private theorem twenty_four_fifty_one_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 17 ≤ ∑ a ∈ I, p a) (hOrd : 48 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 312)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2)
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 24 (p a) (q a) ≤ c a)
    (hPair : ∀ a ∈ I, p a = 1 → q a = 2 → 7 ≤ c a) :
    e ≤ 104 ∧ (e = 104 → ∃ a ∈ I, p a = 2 ∧ c a = 7) := by
  let slack (a : V) := 7 + c a - (7 * p a + q a)
  have hAffine (a : V) (ha : a ∈ I) :=
    twenty_four_fifty_one_affine ⟨p a, by have h := (hOccupied a ha).1; omega⟩
      ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  have hCost (a : V) (ha : a ∈ I) :
      max (nineAnchorConditionedCross 24 (p a) (q a)) (if p a = 1 ∧ q a = 2 then 7 else 0) ≤ c a := by
    apply max_le (hCross a ha)
    split
    · exact hPair a ha ‹p a = 1 ∧ q a = 2›.1 ‹p a = 1 ∧ q a = 2›.2
    · exact Nat.zero_le _
  have hPoint (a : V) (ha : a ∈ I) : 7 * p a + q a + slack a = 7 + c a :=
    Nat.add_sub_of_le ((hAffine a ha).1.trans (Nat.add_le_add_left (hCost a ha) _))
  have hSum := sum_congr (rfl : I = I) hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  refine ⟨by omega, ?_⟩
  intro he
  have hExact : (∑ a ∈ I, p a) = 17 := by omega
  have hZero : (∑ a ∈ I, slack a) = 0 := by omega
  have hTight (a : V) (ha : a ∈ I) : 7 * p a + q a = 7 + c a := by
    have hs := single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) ha
    have ht := hPoint a ha
    omega
  have hCase (a : V) (ha : a ∈ I) :
      (p a = 1 ∧ q a = 0) ∨ (p a = 2 ∧ q a = 0) ∨ (p a = 4 ∧ q a ≤ 1) := by
    apply (hAffine a ha).2
    have h := hCost a ha
    have ht := hTight a ha
    change 7 + max (nineAnchorConditionedCross 24 (p a) (q a)) (if p a = 1 ∧ q a = 2 then 7 else 0) ≤
      7 * p a + q a
    omega
  have hTwo : ∃ a ∈ I, p a = 2 := by
    by_contra! hNone
    have hP (a : V) (ha : a ∈ I) : p a = 1 + 3 * (p a / 3) := by
      rcases hCase a ha with h | h | h
      · simp [h.1]
      · exact (hNone a ha h.1).elim
      · simp [h.1]
    have h := sum_congr (rfl : I = I) hP
    simp only [sum_add_distrib, sum_const, smul_eq_mul, hSize, Nat.mul_one, ← mul_sum] at h
    change (∑ a ∈ I, p a) = 9 + 3 * (∑ a ∈ I, p a / 3) at h
    omega
  obtain ⟨a, ha, hp⟩ := hTwo
  have ht := hTight a ha
  rcases hCase a ha with h | h | h <;> exact ⟨a, ha, hp, by omega⟩

open Classical in
theorem nine_anchor_twenty_four_effective_fifty_one_edge_range {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 24)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    let R := residue (G := G) I
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    (103 ≤ e ∧ e ≤ 104) ∧ (e = 104 → ∃ a ∈ I, (privateGroup (G := G) I a).card = 2 ∧
      crossContacts (G := G) I R a = 7) := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change R.card = 24 at hOrder
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [hOrder] at hPack hOrd hBudget
  have hCross24 (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 24 (p a) (q a) ≤ c a := by
    have h := hCross a ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have hPair (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) (hq : q a = 2) : 7 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have hc := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    rw [hOrder] at hc
    exact hc
  obtain ⟨hCap, hTight⟩ :=
    twenty_four_fifty_one_budget p q c hSize (e := edges) (by omega) hOrd hBudget hLink hCross24 hPair
  have hFloor := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_four_edges_ge_103)
  exact ⟨⟨hFloor, hCap⟩, hTight⟩

end Erdos151.Order67
