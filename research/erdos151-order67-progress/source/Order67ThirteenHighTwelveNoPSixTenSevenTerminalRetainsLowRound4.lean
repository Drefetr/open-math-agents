import Order67ThirteenHighTwelveNoPSixTenSevenTerminalGradesRound4

/-! The original high bare row survives the saturated two-step terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_retains_low_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      EnlargementChain (bareRow G v) J 2 ∧ v ∉ J ∧
      (J ∩ H).card = 7 ∧ (J ∩ U).card = 5 ∧
      5 ≤ bareContacts G (J \ H) v ∧ bareRow G v ∩ H ⊆ J ∧
      (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
      (∀ x ∈ (J ∩ H) \ (J ∩ U), bareDegree G x = 10 ∧ 6 ≤ spokes G H x) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 ∧
      bareContacts G J v = 8 ∧ (∑ x ∈ J, bareDegree G x) = 90 ∧ effective G J = 84 := by
  intro U
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hS7,hK5,hR,hContact,hD,hRaw,hEff⟩ :=
    rank_twelve_no_p_six_ten_seven_terminal_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  have hGrades := rank_twelve_no_p_six_ten_seven_terminal_grades_round4 ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  have hR3 : (bareRow G v ∩ H).card = 3 := by omega
  have hGain : (J ∩ H).card = (bareRow G v ∩ H).card + 2 * 2 := by omega
  have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain hGain).1
  exact ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hS7,hK5,hR,hKeep,
    hGrades.1,hGrades.2,hD,hContact,hRaw,hEff⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_retains_low_round4
end Erdos151.Order67
