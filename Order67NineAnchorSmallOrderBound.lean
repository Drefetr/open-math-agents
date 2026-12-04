import Order67NineAnchorOrderBound
import Order67NineAnchorCrossCosts
import Order67NineAnchorDensityFifteen

/-! Exclude residual orders fifteen and sixteen at effective sum at most 51. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def smallCrossCost (z p q : Nat) (touch : Bool) : Nat :=
  max (nineAnchorConditionedCross z p q) (if touch && (p == 2) then 1 else 0)

private def score (z : Nat) (touch : Bool) : Nat × Nat × Nat × Nat :=
  if z = 15 then (1, 15, 3, 55)
  else if touch then (5, 73, 14, 255)
  else (2, 28, 5, 96)

private theorem small_order_credit_finite : ∀ (order : Fin 2) (touch : Bool) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 →
    let z := 15 + order.val
    let (scale, slope, weight, offset) := score z touch
    slope * p.val + scale * q.val +
        weight * (q.val + nineAnchorRemainderCap (p.val + q.val) + q.val) ≤
      offset + scale * smallCrossCost z p.val q.val touch := by decide +kernel

private theorem small_order_credit {z p q s c : Nat} {touch : Bool}
    (hLow : 15 ≤ z) (hHigh : z ≤ 16) (hP : p + q ≤ 5) (hQ : q ≤ 2)
    (hLink : s ≤ q + nineAnchorRemainderCap (p + q))
    (hCross : smallCrossCost z p q touch ≤ c) :
    let (scale, slope, weight, offset) := score z touch
    slope * p + scale * q + weight * (s + q) ≤ offset + scale * c := by
  let order : Fin 2 := ⟨z - 15, by omega⟩
  have h := small_order_credit_finite order touch ⟨p, by omega⟩ ⟨q, by omega⟩ hP
  have hZ : 15 + order.val = z := by dsimp [order]; omega
  change (let (scale, slope, weight, offset) := score (15 + order.val) touch
    slope * p + scale * q + weight * (q + nineAnchorRemainderCap (p + q) + q) ≤
      offset + scale * smallCrossCost (15 + order.val) p q touch) at h
  rw [hZ] at h
  rcases hScore : score z touch with ⟨scale, slope, weight, offset⟩
  simp only [hScore] at h ⊢
  have hL := Nat.mul_le_mul_left weight (Nat.add_le_add_right hLink q)
  have hC := Nat.mul_le_mul_left scale hCross
  omega

private theorem small_order_joint_budget {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) {ord z e : Nat} {touch : Bool}
    (hSize : I.card = 9) (hLow : 15 ≤ z) (hHigh : z ≤ 16)
    (hLocal : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, smallCrossCost z (p a) (q a) touch ≤ c a)
    (hOrd : 2 * z ≤ ord + (∑ a ∈ I, q a))
    (hLinks : 2 * z ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hBudget : 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * z) :
    let (scale, slope, weight, offset) := score z touch
    scale * (2 * e) + slope * (∑ a ∈ I, p a) + weight * (2 * z) ≤ scale * (11 * z) + 9 * offset := by
  have hPoint (a : V) (ha : a ∈ I) :=
    small_order_credit hLow hHigh (hLocal a ha).1 (hLocal a ha).2.1 (hLocal a ha).2.2 (hCross a ha)
  rcases hScore : score z touch with ⟨scale, slope, weight, offset⟩
  simp only [hScore] at hPoint ⊢
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have hOrd' := Nat.mul_le_mul_left scale hOrd
  have hLinks' := Nat.mul_le_mul_left weight hLinks
  have hBudget' := Nat.mul_le_mul_left scale hBudget
  rw [show 13 * z = 2 * z + 11 * z by omega] at hBudget'
  simp only [Nat.mul_add] at hBudget' hOrd'
  omega

open Classical in
private theorem size_two_touches_sparse_sixteen {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {a : Fin 67} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 16)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 33)
    (hp : (privateGroup (G := G) I a).card = 2) :
    1 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  by_contra! hZero
  change R.card = 16 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 33 at hEdges
  change crossContacts (G := G) I R a < 1 at hZero
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  have hTR : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hEq : T = R := eq_of_subset_of_card_le hTR (by omega)
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ R) (hIndep : G.IsIndepSet J) : J.card ≤ 3 := by
    have hJT : J ⊆ T := by rwa [hEq]
    have hb := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJT hIndep
    omega
  have hDegree (x : Fin 67) (hx : x ∈ R) : 7 ≤ (R.filter (G.Adj x)).card := by
    let S := R.filter fun y => y ≠ x ∧ ¬ G.Adj x y
    have hSmall : S.card ≤ 8 := card_le_eight_of_independent_two hG (fun J hJ hJInd => by
      have hNew := hInd (insert x J) (insert_subset hx fun _ hy => (mem_filter.mp (hJ hy)).1)
        (indep_insert_of_misses hJInd fun _ hy => (mem_filter.mp (hJ hy)).2.2)
      have hOut : x ∉ J := fun h => (mem_filter.mp (hJ h)).2.1 rfl
      rw [card_insert_of_notMem hOut] at hNew
      omega)
    have hMiss : R.filter (fun y => ¬ G.Adj x y) = insert x S := by
      ext y
      by_cases hy : y = x
      · subst y
        simpa [S] using hx
      · simp [S, hy]
    have hOut : x ∉ S := fun h => (mem_filter.mp h).2.1 rfl
    have hSplit := card_filter_add_card_filter_not (s := R) (G.Adj x)
    rw [hMiss, card_insert_of_notMem hOut] at hSplit
    omega
  have hSum := sum_le_sum hDegree
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hR] at hSum
  omega

open Classical in
theorem nine_anchor_residue_order_ge_seventeen {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    17 ≤ (residue (G := G) I).card := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change 17 ≤ R.card
  by_contra! hHigh
  have hLow := nine_anchor_residue_order_ge_fifteen hG hNo14 hI hLocal hSize hPack
  change 15 ≤ R.card at hLow
  have hP := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hP
  rw [hSize] at hP
  have hOrd : 2 * R.card ≤ ord + ∑ a ∈ I, q a := (ordinary_residue_contacts hLocal).2
  have hLinks : 2 * R.card ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum] at hBudget
  have h1 := small_order_joint_budget p q s c (touch := false) hSize hLow (by omega)
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha)
    (fun a ha => by simpa [smallCrossCost] using nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha)
    hOrd hLinks hBudget
  change (let (scale, slope, weight, offset) := score R.card false
    scale * (2 * edges) + slope * (∑ a ∈ I, p a) + weight * (2 * R.card) ≤
      scale * (11 * R.card) + 9 * offset) at h1
  by_cases h15 : R.card = 15
  · have hEdges : 27 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize h15
      (fun _ _ => residual_fifteen_four_five_edges_ge_27)
    norm_num [score, h15] at h1
    omega
  have h16 : R.card = 16 := by omega
  norm_num [score, h16] at h1
  have hEdges : 32 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize h16
    (fun _ _ => residual_sixteen_edges_ge_32)
  have hCeiling : edges ≤ 33 := by omega
  have h2 := small_order_joint_budget p q s c (touch := true) hSize hLow (by omega)
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha)
    (fun a ha => by
      refine max_le (nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha) ?_
      by_cases hp : p a = 2
      · simpa [hp] using size_two_touches_sparse_sixteen hG hNo14 hI hSize ha h16 hCeiling hp
      · simp [hp]) hOrd hLinks hBudget
  change (let (scale, slope, weight, offset) := score R.card true
    scale * (2 * edges) + slope * (∑ a ∈ I, p a) + weight * (2 * R.card) ≤
      scale * (11 * R.card) + 9 * offset) at h2
  norm_num [score, h16] at h2
  omega

end Erdos151.Order67
