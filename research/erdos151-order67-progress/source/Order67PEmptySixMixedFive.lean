import Order67PEmptySixMixedFour

/-! Five-hub bare mixed terminals admit at most two grade-eight hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_five_exception_bound
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J) (hv : v ∈ J ∩ H)
    (huv : Bare G u v) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 5 →
    (U.filter (fun y => bareDegree G y = 8)).card ≤ 2 ∧
      ((∑ x ∈ J, bareDegree G x) + (U.filter (fun y => bareDegree G y = 8)).card ≤ 90) ∧
      ((∑ x ∈ J, bareDegree G x) + (U.filter (fun y => bareDegree G y = 8)).card = 90 →
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 2 →
        ∀ x ∈ J ∩ (H \ U), bareDegree G x = 10 ∧ spokes G H x = 6) := by
  intro U hk
  let E := U.filter fun y => bareDegree G y = 8
  let S := J ∩ H
  let B := ∑ x ∈ J, bareDegree G x
  have hU6 : U.card = 6 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hO : U \ J = {u} := by
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk,hU6] at hPart
    have hEq : ({u} : Finset (Fin 67)) ⊆ U \ J := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩)
    exact (eq_of_subset_of_card_le hEq (by rw [card_singleton]; omega)).symm
  have hRoot : bareDegree G u ≠ 8 := by
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨(mem_inter.mp hv).2,huv⟩⟩
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
    omega
  have hES : E ⊆ S := by
    intro x hx
    obtain ⟨hxU,hx8⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨?_,(mem_filter.mp hxU).1⟩
    by_contra h
    have huE : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,h⟩
    rw [hO] at huE
    exact hRoot (mem_singleton.mp huE ▸ hx8)
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ E then 1 else 0) + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      by_cases hxE : x ∈ E
      · have h8 := (mem_filter.mp hxE).2
        simp [hxU,hxE,h8]
      · simp [hxU,hxE]
        omega
    · have hxE : x ∉ E := fun h => hxU (mem_filter.mp h).1
      simpa [hxU,hxE] using noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hSF : S.filter (fun x => x ∈ E) = E := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hES h,h⟩⟩
  have hSU : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hSF,hSU,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hk] at hSum
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hL
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card = 7 at ht
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
  have hDown := cone_terminal_raw_ge_floor_add_retained hJ huJ hv huv hf
  change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hDown
  have hCap : E.card ≤ 2 := by omega
  have hRaw : B + E.card ≤ 90 := by omega
  refine ⟨hCap,hRaw,?_⟩
  intro hSat hDef x hx
  change B + E.card = 90 at hSat
  have hSumEq :
      (∑ x ∈ S, (bareDegree G x + (if x ∈ E then 1 else 0) + (if x ∈ U then 1 else 0))) =
        ∑ _x ∈ S, 10 := by
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hSF,hSU,
      sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hk]
    omega
  have hExact := (sum_eq_sum_iff_of_le hEach).mp hSumEq
  let X := H \ U
  have hxX : x ∈ J ∩ X := hx
  have hT2 : (J ∩ X).card = 2 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext z
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext z; simp [X,and_assoc]
    rw [hEq,hDiff,hk] at hPart
    change (J ∩ X).card + 5 = S.card at hPart
    omega
  have hXgrade (y : Fin 67) (hy : y ∈ J ∩ X) :
      y ∈ S ∧ bareDegree G y = 10 ∧ spokes G H y ≤ 6 := by
    obtain ⟨hyJ,hyX⟩ := mem_inter.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hyE : y ∉ E := fun h => hyU (mem_filter.mp h).1
    have hyS : y ∈ S := mem_inter.mpr ⟨hyJ,hyH⟩
    have hy10 : bareDegree G y = 10 := by simpa [hyU,hyE] using hExact y hyS
    have hn7 : spokes G H y ≠ 7 := fun h => noP_six_no_ten_seven hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hyH h hy10
    have hn8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    exact ⟨hyS,hy10,by have := hSpokes y hyH; omega⟩
  have hOther : 0 < ((J ∩ X).erase x).card := by rw [card_erase_of_mem hxX,hT2]; decide
  obtain ⟨y,hy⟩ := card_pos.mp hOther
  obtain ⟨hyx,hyX⟩ := mem_erase.mp hy
  obtain ⟨hxS,hx10,hx6⟩ := hXgrade x hxX
  obtain ⟨hyS,_,hy6⟩ := hXgrade y hyX
  have hSub : ({y,x} : Finset (Fin 67)) ⊆ S := insert_subset hyS (singleton_subset_iff.mpr hxS)
  have hTwo := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
    (f := fun z => 7 - spokes G H z)
  rw [sum_insert (by simp [hyx]),sum_singleton] at hTwo
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDef
  exact ⟨hx10,by omega⟩

#print axioms noP_six_bare_mixed_five_exception_bound
end Erdos151.Order67.ThirteenHighThirteen
