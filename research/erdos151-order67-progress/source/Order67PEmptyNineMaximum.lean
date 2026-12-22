import Order67PEmptyNineNoGradeTen

/-! Overlap bound on selected eight-spoke highs with a bare high mate. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_nine_selected_mates_weighted_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hI : G.IsIndepSet I) :
    let U := H.filter fun y => spokes G H y = 8
    let M := (I ∩ U).filter (fun y => 0 < bareContacts G H y)
    M.card * ((I ∩ U).card - 6) ≤
      ∑ y ∈ lows H, bareContacts G I y * (bareContacts G I y - 2) := by
  let U := H.filter fun y => spokes G H y = 8
  let M := (I ∩ U).filter (fun y => 0 < bareContacts G H y)
  let K := (I ∩ U).card
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  have hM : M ⊆ I := (filter_subset _ _).trans inter_subset_left
  have hWeight := selected_spoke_excess_count (G := G) (H := H) hM (q := K - 6) (by
    intro u hu
    obtain ⟨huIU,huPos⟩ := mem_filter.mp hu
    obtain ⟨huI,huU⟩ := mem_inter.mp huIU
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨v,hv⟩ := card_pos.mp huPos
    obtain ⟨hvH,huv⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,_,hvJ,_,hRet⟩ := noP_eight_spoke_qualifying_terminal
      hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear hCount.ge
      huH hu8 hvH huv.1
    have huJ : u ∉ J := fun h => hJ h hvJ huv.1.ne huv.1
    let C := (lows H).filter (Bare G u)
    have hEq : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    have hO := noP_overlap_of_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
      hI hJ huH hu8 huI huJ hvH hvJ huv
      (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP)
    change K + (J ∩ U).card + (C ∩ J).card ≤ U.card + 8 + _ at hO
    rw [hEq] at hO
    change 11 ≤ (J ∩ U).card + ((J \ H).filter (Bare G u)).card at hRet
    have hU : U.card = 9 := hCount
    omega)
  exact hWeight

#print axioms noP_nine_selected_mates_weighted_bound

open Classical in
theorem noP_nine_maximum_width_le_eight_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) (hWidth : (I ∩ H).card ≤ 8) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let X := S \ U
  let M := T.filter (fun y => 0 < bareContacts G H y)
  let D := ∑ x ∈ S, (7 - spokes G H x)
  let E := ∑ y ∈ lows H, (bareContacts G I y - 2)
  let W := ∑ y ∈ lows H, bareContacts G I y * (bareContacts G I y - 2)
  have hU : U.card = 9 := hCount
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨hxI,hxU⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hxI,(mem_filter.mp hxU).1⟩
  have hWidth' : S.card ≤ 8 := hWidth
  have hTS := card_le_card hT
  have hSX : S \ T = X := by
    ext x
    simp only [S,T,X,mem_sdiff,mem_inter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hT
  rw [hSX] at hPart
  have hPartL := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPartL
  have hBudget := noP_maximum_low_excess_budget hG hNo14 hH hLow hSpokes hAlpha hP hI hI13
  change 4 + U.card + D + E ≤ 2 * T.card at hBudget
  have hWeight := noP_nine_selected_mates_weighted_bound hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hI
  change M.card * (T.card - 6) ≤ W at hWeight
  have hW (b : ℕ) (hb : ∀ y ∈ lows H, bareContacts G I y ≤ b) : W ≤ b * E := by
    rw [show W = _ from rfl, show E = _ from rfl, mul_sum]
    exact sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hb y hy)
  obtain ⟨_,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  have hSumT : (∑ x ∈ T, bareDegree G x) ≤ 8 * T.card + M.card := by
    have hEach (x : Fin 67) (hx : x ∈ T) :
        bareDegree G x ≤ 8 + (if 0 < bareContacts G H x then 1 else 0) := by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      have hCap := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
      have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
      split <;> omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, mul_one, Nat.mul_comm T.card 8] at hSum
    exact hSum
  have hSumX (hD : D ≤ 1) : (∑ x ∈ X, bareDegree G x) ≤ 10 * X.card := by
    have hEach (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 10 := by
      have hxS := (mem_sdiff.mp hx).1
      have hDx := single_le_sum (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hxS
      have hxH := (mem_inter.mp hxS).2
      exact hNear x hxH (by change 7 - spokes G H x ≤ D at hDx; omega)
    have hSum := sum_le_sum hEach
    simpa [Nat.mul_comm] using hSum
  have hSumL : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    have hSum := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm] using hSum
  have hRaw := maximum_raw_sum_ge_ninety_five_add_low_excess (H := H) hNo14 hI hI13
  change 95 + E ≤ _ at hRaw
  have hSplitS := sum_sdiff (f := bareDegree G) hT
  rw [hSX] at hSplitS
  have hSplitI := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + _ = _ at hSplitI
  rw [sdiff_inter_self_left] at hSplitI
  have hK : T.card = 7 ∨ T.card = 8 := by omega
  rcases hK with h7 | h8
  · have hXT := hSumX (by omega)
    have hW3 := hW 3 (by
      intro y hy
      have hOne := single_le_sum (f := fun x => bareContacts G I x - 2)
        (fun _ _ => Nat.zero_le _) hy
      change bareContacts G I y - 2 ≤ E at hOne
      omega)
    rw [h7] at hWeight
    norm_num at hWeight
    omega
  · have hX0 : X.card = 0 := by omega
    have hW5 := hW 5 (fun y hy =>
      (card_le_card (filter_subset_filter (Bare G y) (subset_univ I))).trans
        (hLow y (mem_sdiff.mp hy).2))
    have hSX0 : X = ∅ := card_eq_zero.mp hX0
    rw [hSX0, sum_empty, zero_add] at hSplitS
    have hM8 : M.card ≤ 8 := (card_le_card (filter_subset _ _)).trans_eq h8
    rw [h8] at hWeight
    norm_num at hWeight
    omega

#print axioms noP_nine_maximum_width_le_eight_false

end Erdos151.Order67.ThirteenHighThirteen
