import Order67PEmptyFourNoMixedEleven
import Order67PEmptyFourNoTwelve

/-! Without bare mixed edges the four hubs are ordinary high isolates. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_no_mixed_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v) :
    ∀ a ∈ H, spokes G H a = 8 → ∀ v ∈ H, ¬ G.Adj a v := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have h4 : U.card = 4 := hCount
  have h9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,h4]
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have hEleven := noP_four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx
    have hTwelve := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have hThirteen := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hUpper := (bare_degree_le_independence_number G x).trans_eq hAlpha
    omega
  have h7 (x : Fin 67) (hx : x ∈ H) (hx7 : spokes G H x = 7) : bareDegree G x ≤ 9 := by
    have h10 := hGrade x hx
    have hn : bareDegree G x ≠ 10 := fun hb => noP_four_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx hx7 hb
    omega
  intro a ha ha8 v hv hav
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G a)) : ¬ G.Adj v x :=
    fun hh => (mem_filter.mp hx).2.2 ⟨v,hav.symm,hh⟩
  obtain ⟨J,hJ,hLoc,hvJ,haJ,h⟩ :=
    noP_four_missed_high_exact_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha8 hv hMiss
  let S := J ∩ H
  let T := J ∩ X
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let d := ∑ x ∈ S, (7 - spokes G H x)
  have hPart : S.card = k + T.card := by
    have hh := card_sdiff_add_card_inter S U
    have he : S ∩ U = J ∩ U := by ext x; simp only [S,U,mem_inter,mem_filter]; tauto
    have hd : S \ U = T := by ext x; simp [S,T,X,and_assoc]
    rw [he,hd] at hh
    change T.card + k = S.card at hh
    omega
  have hk3 : k ≤ 3 := by
    have hsub : J ∩ U ⊆ U.erase a := fun x hx =>
      mem_erase.mpr ⟨fun he => haJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,ha8⟩),h4] at hh
    exact hh
  rcases h with ⟨hn,ht,_,hLower,hD⟩ | ⟨hn,ht,_,hk,hD⟩
  · have h78 : 78 ≤ B := by
      change (if Bare G a v then 79 else 78) ≤ B at hLower
      split at hLower <;> omega
    have hEachD (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x ≤ 9 + (7 - spokes G H x) := by
      have hxH := (mem_inter.mp hx).2
      have hs := hSpokes x hxH
      have hb := hGrade x hxH
      by_cases hx8 : spokes G H x = 8
      · have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
        omega
      · by_cases hx7 : spokes G H x = 7
        · have hh := h7 x hxH hx7
          omega
        · omega
    have hEachT (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + if x ∉ U then 1 else 0 := by
      have hxH := (mem_inter.mp hx).2
      by_cases hxU : x ∈ U
      · simpa [hxU] using noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
          hxH (mem_filter.mp hxU).2
      · simpa [hxU] using hGrade x hxH
    have hd := sum_le_sum hEachD
    have hT := sum_le_sum hEachT
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hd
    have he : S.filter (fun x => x ∉ U) = T := by ext x; simp [S,T,X,and_assoc]
    rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,he,sum_const,smul_eq_mul,mul_one] at hT
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + d at hd
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + T.card at hT
    have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hL
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCut := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCut
    change S.card = 5 at ht
    change d + 2 ≤ 2 * k at hD
    omega
  · let Y := X \ J
    let W := (H \ J).erase a
    let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
    change d + bareRemainingExcess G H J a + (∑ y ∈ W, q y) = 0 at hD
    change k = 3 at hk
    change S.card = 7 at ht
    have hT4 : T.card = 4 := by omega
    have hY5 : Y.card = 5 := by
      have hh := card_sdiff_add_card_inter X J
      rw [inter_comm X J,h9] at hh
      change Y.card + T.card = 9 at hh
      omega
    have hRow (x : Fin 67) (hx : x ∈ T) : bareContacts G Y x ≤ 2 := by
      obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
      have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
      have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ d at hh
      have hn8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
      have hs := hSpokes x hxH
      have hb := h7 x hxH (by omega)
      obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
      have hl : bareContacts G Y x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
      omega
    have hCol (y : Fin 67) (hy : y ∈ Y) : 2 ≤ bareContacts G T y := by
      obtain ⟨⟨hyH,hyU⟩,hyJ⟩ := (mem_sdiff.mp hy).imp_left mem_sdiff.mp
      have hya : y ≠ a := fun he => hyU (he ▸ mem_filter.mpr ⟨ha,ha8⟩)
      have hyW : y ∈ W := mem_erase.mpr ⟨hya,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
      have hDef := single_le_sum (s := W) (f := q) (fun _ _ => Nat.zero_le _) hyW
      change 2 - bareContacts G S y - (if y ∈ U then 1 else 0) ≤ _ at hDef
      rw [if_neg hyU,tsub_zero] at hDef
      have hh : S.filter (Bare G y) = T.filter (Bare G y) := by
        apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter Subset.rfl sdiff_subset))
        intro x hx
        obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
        have hxU : x ∉ U := fun h =>
          hNoMixed x hxH (mem_filter.mp h).2 y hyH (fun e => hyU (mem_filter.mpr ⟨hyH,e⟩))
            ⟨hyx.1.symm,fun ⟨z,hzx,hzy⟩ => hyx.2 ⟨z,hzy,hzx⟩⟩
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩,hyx⟩
      have he : bareContacts G S y = bareContacts G T y := congrArg card hh
      omega
    have hUp := sum_le_sum hRow
    have hLo := sum_le_sum hCol
    rw [sum_bareContacts_comm T Y,sum_const,smul_eq_mul,hT4] at hUp
    rw [sum_const,smul_eq_mul,hY5] at hLo
    exact (by decide : ¬ (5 * 2 ≤ 4 * 2)) (hLo.trans hUp)

#print axioms noP_four_no_mixed_isolation
end Erdos151.Order67.ThirteenHighThirteen