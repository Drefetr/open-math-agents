import Order67PEmptyFourTenSevenTerminal

/-! Saturation of any width-six twelve-terminal in the four-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_four_width_six_grade_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hJ : G.IsIndepSet J) (huJ : u ∉ J) (hJ12 : J.card = 12)
    (hLocal : OrdinaryLocal G J) (hS6 : (J ∩ H).card = 6)
    (hr : 5 ≤ bareContacts G (J \ H) u)
    (hd : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 3 →
    (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
    (∀ x ∈ J ∩ (H \ U), bareDegree G x = 10 ∧ spokes G H x = 7) ∧
    bareContacts G J u = 5 ∧ (∀ y, y ≠ u → bareContacts G J y ≤ 2) := by
  intro U hk
  let S := J ∩ H
  let B := ∑ x ∈ J, bareDegree G x
  have hSP (x : Fin 67) (hx : x ∈ S) : 7 ≤ spokes G H x := by
    have hh := single_le_sum (s := S) (f := fun v => 7 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hx
    change (∑ v ∈ S, (7 - spokes G H v)) = 0 at hd
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have h7 := hSP x hx
    by_cases hh : x ∈ U
    · have h8 := (mem_filter.mp hh).2
      simp [hh]
      omega
    · simp [hh]
      omega
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hk] at hSum
  change (∑ x ∈ S, bareDegree G x) + 3 ≤ S.card * 10 at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card = 6 at hS6
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hJ12
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hb : B = 87 := by omega
  have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 1 else 0)) = ∑ _x ∈ S, 10 := by
    rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hk]
    omega
  have hEqual := (sum_eq_sum_iff_of_le hEach).mp hEq
  refine ⟨?_,?_,by omega,?_⟩
  · intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hh := hEqual x (mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩)
    simp [hxU] at hh
    omega
  · intro x hx
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
    have hh := hEqual x hxS
    have h7 := hSP x hxS
    have h8 := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    simp [hxU] at hh
    omega
  · intro y hy
    by_cases hyJ : y ∈ J
    · have he : J.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
        hJ hyJ (mem_filter.mp hz).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1
      change (J.filter (Bare G y)).card ≤ 2
      simp [he]
    · have hh := effective_sum_add_two_excess_le_bare_sum hJ huJ hyJ hy.symm
      change effective G J + (bareContacts G J u - 2) + (bareContacts G J y - 2) ≤ B at hh
      omega

#print axioms noP_four_width_six_grade_profile
end Erdos151.Order67.ThirteenHighThirteen