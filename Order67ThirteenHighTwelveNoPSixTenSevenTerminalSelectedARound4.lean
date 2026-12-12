import Order67ThirteenHighTwelveNoPSixTenSevenTerminalGradesRound4

/-! A saturated ten-seven terminal selects another ten-seven high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_selects_ten_seven_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ12 : J.card = 12) (hS7 : (J ∩ H).card = 7)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hRaw : (∑ x ∈ J, bareDegree G x) = 90)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1) :
    ∃ x ∈ J ∩ H, bareDegree G x = 10 ∧ spokes G H x = 7 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let T := J ∩ U
  let E := S \ T
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hE2 : E.card = 2 := by
    change (S \ T).card = 2
    rw [card_sdiff_of_subset hTS,hS7,hK5]
  have hExist : ∃ x ∈ E, spokes G H x = 7 := by
    by_contra! hn
    have hEach (x : Fin 67) (hx : x ∈ E) : 1 ≤ 7 - spokes G H x := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hxNot8 : spokes G H x ≠ 8 := by
        intro hh
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hh⟩⟩)
      have hc := ctx.spokesCap x hxH
      have hn7 := hn x hx
      omega
    have hs := sum_le_sum (s := E) hEach
    rw [sum_const,smul_eq_mul,hE2] at hs
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (show E ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ S, (7 - spokes G H x)) ≤ 1 at hD
    omega
  obtain ⟨x,hx,hx7⟩ := hExist
  have hg := rank_twelve_no_p_six_ten_seven_terminal_grades_round4 ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hx10 := (hg.2 x hx).1
  exact ⟨x,(mem_sdiff.mp hx).1,hx10,hx7⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_selects_ten_seven_round4
end Erdos151.Order67
