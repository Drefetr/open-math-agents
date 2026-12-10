import Order67PEmptyFiveGradeCap

/-! An eleven-vertex cone terminal always selects a (10,7) high. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_eleven_terminal_uses_ten_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : J.card = 11)
    (ht : (J ∩ H).card = 5) (hr : bareContacts G (J \ H) u = 6)
    (hB : (∑ x ∈ J, bareDegree G x) = 78) :
    ∃ x ∈ J ∩ H, bareDegree G x = 10 ∧ spokes G H x = 7 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hU5 : U.card = 5 := hCount
  have hS5 : S.card = 5 := ht
  have hB78 : B = 78 := hB
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
  have hM := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
  simp only [hu8,if_true] at hM
  change 74 + U.card + bareContacts G (J \ H) u + δ + _ + _ ≤
    5 * J.card + 27 + 2 * k at hM
  rw [hU5,hr,hn] at hM
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      simp [hxU]
      omega
    · simpa [hxU] using noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hSum := sum_le_sum hEach
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 10 at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hk2 : k = 2 := by omega
  have hδ : δ ≤ 1 := by omega
  by_contra! hNo
  have hNew (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have h10 := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have h8 := hSpokes x hxH
    by_cases hx8 : spokes G H x = 8
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
      omega
    by_cases hx7 : spokes G H x = 7
    · have hne : bareDegree G x ≠ 10 := fun h => hNo x hx h hx7
      omega
    · omega
  have hNewSum := sum_le_sum hNew
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hNewSum
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + δ at hNewSum
  omega

#print axioms noP_five_eleven_terminal_uses_ten_seven
end Erdos151.Order67.ThirteenHighThirteen
