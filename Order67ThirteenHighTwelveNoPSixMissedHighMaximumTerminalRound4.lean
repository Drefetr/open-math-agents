import Order67ThirteenHighTwelveNoPSixTenSevenImpossibleRound4
import Order67ThirteenHighTwelveNoPSixConeElevenTerminalGradesRound4
import Order67ThirteenHighTwelveNoPSixConeTerminalRound4

/-! Every missed-high cone reaches a maximum terminal in the six-mark branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_missed_high_maximum_terminal_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H)
    (hMiss : ∀ l ∈ (lows H).filter (Bare G u), ¬ G.Adj v l) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      EnlargementChain (insert v ((lows H).filter (Bare G u))) J 3 ∧ v ∈ J ∧
      (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 := by
  obtain ⟨J,m,hJ,hLoc,hChain,hSize,hvJ,hCases⟩ :=
    rank_twelve_no_p_six_cone_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH hMiss
  rcases hCases with h11 | h12
  · obtain ⟨hn,hs5,hr⟩ := h11
    let U := H.filter fun y => spokes G H y = 8
    let E := (J ∩ H) \ (J ∩ U)
    have hTwo := rank_twelve_no_p_six_cone_eleven_two_marks_round4 ctx hH hAlpha hP h6 huH hu8 hJ hLoc hn (by omega) hr
    change (J ∩ U).card = 2 ∧ _ at hTwo
    have hShape := rank_twelve_no_p_six_cone_eleven_shape_round4 ctx hH hAlpha hP h6 huH hu8 hJ hLoc hn (by omega) hr
    have hGrades := rank_twelve_no_p_six_cone_eleven_terminal_grades_round4 ctx hH hAlpha hP h6 hn hs5 hTwo.1 hShape.2.1 hTwo.2
    have hTS : J ∩ U ⊆ J ∩ H := inter_subset_inter_left (filter_subset _ _)
    have hE3 : E.card = 3 := by
      change ((J ∩ H) \ (J ∩ U)).card = 3
      rw [card_sdiff_of_subset hTS,hs5,hTwo.1]
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < E.card)
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hxGrade := hGrades.2 x hx
    exact (rank_twelve_no_p_six_excludes_ten_seven_round4 ctx hH hAlpha hP h6 hxH hxGrade.1 hxGrade.2).elim
  · obtain ⟨hn,hs,hr⟩ := h12
    have hm : m = 3 := by omega
    subst m
    exact ⟨J,hJ,hLoc,hn,hChain,hvJ,hs,hr⟩

#print axioms rank_twelve_no_p_six_missed_high_maximum_terminal_round4
end Erdos151.Order67
