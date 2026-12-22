import Order67PEmptyEightMixedGrade
import Order67ThirteenHighThirteenPSevenSupport

/-! High-graph isolation in the eight-spoke class when there are no mixed edges. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_or_eight_no_mixed_implies_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter fun y => spokes G H y = 8).card)
    (hCountUpper : (H.filter fun y => spokes G H y = 8).card ≤ 8)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v := by
  intro u hu hu8 v hv huv
  by_cases hv8 : spokes G H v = 8
  · let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    have hU : 7 ≤ U.card := hCount
    have hA : U.card ≤ 8 := hCountUpper
    have hUH : U ⊆ H := filter_subset _ _
    have hX : X.card + U.card = 13 := by
      have h := card_sdiff_add_card_eq_card hUH
      change X.card + U.card = H.card at h
      omega
    obtain ⟨J,_,_,_,huJ,_,ht,_,hSlack⟩ :=
      noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hCountUpper
        hu hu8 hv (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
    let S := J ∩ H
    let T := J ∩ X
    let Y := X \ J
    let W := (H \ J).erase u
    let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
    let d := ∑ x ∈ S, (7 - spokes G H x)
    let k := (J ∩ U).card
    have hS7 : S.card = 7 := ht
    change d + _ + (∑ y ∈ W, q y) + U.card + 2 ≤ 2 * k at hSlack
    have hT : S \ U = T := by
      ext x
      simp only [S,T,X,mem_inter,mem_sdiff]
      tauto
    have hInt : S ∩ U = J ∩ U := by
      ext x
      simp only [U,S,mem_filter,mem_inter]
      tauto
    have hPart := card_sdiff_add_card_inter S U
    rw [hT,hInt] at hPart
    change T.card + k = S.card at hPart
    have hY := card_sdiff_add_card_inter X J
    rw [inter_comm X J] at hY
    change Y.card + T.card = X.card at hY
    have hYW : Y ⊆ W := by
      intro y hy
      obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
      obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
      exact mem_erase.mpr ⟨fun he => hyU (he ▸ mem_filter.mpr ⟨hu,hu8⟩),
        mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
    have hContacts (y : Fin 67) (hy : y ∈ Y) : bareContacts G S y = bareContacts G T y := by
      obtain ⟨hyH,hyU⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
      have hy8 : spokes G H y ≠ 8 := fun he => hyU (mem_filter.mpr ⟨hyH,he⟩)
      change (S.filter (Bare G y)).card = (T.filter (Bare G y)).card
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · intro ⟨hxS,hyx⟩
        have hxU : x ∉ U := fun hx => hNoMixed x (mem_filter.mp hx).1
          (mem_filter.mp hx).2 y hyH hy8 hyx.1.symm
        exact ⟨hT ▸ mem_sdiff.mpr ⟨hxS,hxU⟩,hyx⟩
      · intro ⟨hxT,hyx⟩
        exact ⟨(mem_sdiff.mp (hT.symm ▸ hxT)).1,hyx⟩
    have hBound : 2 * Y.card ≤
        (∑ y ∈ W, q y) + ∑ y ∈ Y, bareContacts G T y := by
      have hEach (y : Fin 67) (hy : y ∈ Y) : 2 ≤ q y + bareContacts G T y := by
        have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
        simp only [q,if_neg hyU,Nat.sub_zero,hContacts y hy]
        omega
      have hSum := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm Y.card 2] at hSum
      have hLe := sum_le_sum_of_subset_of_nonneg hYW (f := q) (fun _ _ _ => Nat.zero_le _)
      omega
    have hCases : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hCases with h5 | h6 | h7
    · let b := if U.card = 8 then 2 else 3
      obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_eight_spoke_count_ge_seven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount
      have hTS : T ⊆ S := fun x hx => (mem_sdiff.mp (hT.symm ▸ hx)).1
      have hEach (x : Fin 67) (hx : x ∈ T) :
          bareContacts G Y x ≤ b + (7 - spokes G H x) := by
        have hxS := (mem_sdiff.mp (hT.symm ▸ hx)).1
        have hxH := (mem_inter.mp hxS).2
        have hxU := (mem_sdiff.mp (hT.symm ▸ hx)).2
        have hx8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
        have hDef := single_le_sum (f := fun y => 7 - spokes G H y)
          (fun _ _ => Nat.zero_le _) hxS
        change 7 - spokes G H x ≤ d at hDef
        have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
        have hSub : Y ⊆ H := fun y hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).1
        have hLe : bareContacts G Y x ≤ bareContacts G H x :=
          card_le_card (filter_subset_filter (Bare G x) hSub)
        by_cases he : U.card = 8
        · have h8 : (H.filter fun y => spokes G H y = 8).card = 8 := he
          have hx7 : spokes G H x = 7 := by have := hSpokes x hxH; omega
          have h10 := noP_eight_no_mixed_seven_spoke_grade_ne_ten
            hG hNo14 hH hLow hSpokes hAlpha hP h8 hNoMixed hxH hx7
          have h11 := noP_eight_bare_grade_ne_eleven hG hNo14 hH hLow hSpokes hAlpha hP h8 hxH
          have hB := hGrade x hxH
          simp only [b,if_pos he]
          omega
        · have hB := hNear x hxH (by omega)
          simp only [b,if_neg he]
          omega
      have hSum := sum_le_sum hEach
      rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
      have hDef := sum_le_sum_of_subset_of_nonneg hTS
        (f := fun x => 7 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
      change _ ≤ d at hDef
      rw [sum_bareContacts_comm] at hBound
      have ht2 : T.card = 2 := by omega
      rw [ht2] at hSum
      by_cases he : U.card = 8
      · simp only [b,if_pos he] at hSum
        omega
      · simp only [b,if_neg he] at hSum
        omega
    · have hEach (y : Fin 67) (_ : y ∈ Y) : bareContacts G T y ≤ 1 :=
        (card_filter_le _ _).trans (by omega)
      have hSum := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,mul_one] at hSum
      omega
    · have hEach (y : Fin 67) (_ : y ∈ Y) : bareContacts G T y ≤ 0 :=
        (card_filter_le _ _).trans (by omega)
      have hSum := sum_le_sum hEach
      rw [sum_const,smul_eq_mul,mul_zero] at hSum
      omega
  · exact hNoMixed u hu hu8 v hv hv8 huv

#print axioms noP_seven_or_eight_no_mixed_implies_isolated

open Classical in
theorem noP_eight_no_mixed_implies_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v :=
  noP_seven_or_eight_no_mixed_implies_isolated hG hNo14 hH hLow
    hSpokes hAlpha hP (by omega) hCount.le hNoMixed

#print axioms noP_eight_no_mixed_implies_isolated

end Erdos151.Order67.ThirteenHighThirteen
