import Order67PEmptyFourTenSevenOffRoot
import Order67PEmptyFourNoTwelve

/-! Raw sum 91 saturates every selected grade of a four-hub type-A terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_ten_seven_full_grade
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    U ⊆ J → (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 →
    (91 ≤ ∑ z ∈ J, bareDegree G z) →
    (∀ x ∈ J ∩ (H \ U), bareDegree G x = 10) := by
  intro U hUJ hd hB
  let S := J ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      rw [if_pos hxU]
      omega
    · have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have h6 := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hx
      have h11 : bareDegree G x ≠ 11 := by
        intro h
        have hs : spokes G H x = 6 := by change (∑ v ∈ S, _) ≤ 1 at hd; omega
        exact noP_four_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH hs h
      have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
      have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
      rw [if_neg hxU,add_zero]
      omega
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  have hk : k = 4 := (congrArg card (inter_eq_right.mpr hUJ)).trans hCount
  change S.card = 7 at ht
  change 91 ≤ B at hB
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 10 at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 1 else 0)) = ∑ _x ∈ S, 10 := by
    rw [sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
    change (∑ x ∈ S, bareDegree G x) + k = S.card * 10
    omega
  have hExact := (sum_eq_sum_iff_of_le hEach).mp hEq
  intro x hx
  obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
  simpa [hxU] using hExact x (mem_inter.mpr ⟨hxJ,hxH⟩)

#print axioms noP_four_ten_seven_full_grade
end Erdos151.Order67.ThirteenHighThirteen