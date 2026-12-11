import Order67ThirteenHighTenSelectedMateActualRowsRound4
/-! Actual five-spoke vertex and its given low-grade high mate keep their successor data. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_five_spoke_given_mate_actual_successor_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {y u : Fin 67} (hyH : y ∈ H) (hy9 : bareDegree G y = 9)
    (hy5 : spokes G H y = 5) (huH : u ∈ H) (hyu : Bare G y u)
    (huGrade : bareDegree G u ≤ 8) :
    PureAt G y ∧
    (OrdinaryLocal G (bareRow G y) →
      (bareRow G y ∩ H).card = 4 ∧
      34 ≤ (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ∧
      2 ≤ ((bareRow G y ∩ H).filter (fun x => bareDegree G x = 9)).card) ∧
    (¬ OrdinaryLocal G (bareRow G y) →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
        OrdinaryEnlargementStep G (bareRow G y) J ∧ y ∉ J ∧
        3 ≤ bareContacts G (J ∩ H) y ∧ 5 ≤ (J ∩ H).card ∧ (J ∩ H).card ≤ 6 ∧
        69 - 5 * (10 - (J ∩ H).card) ≤ ∑ x ∈ J ∩ H, bareDegree G x) := by
  refine ⟨thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
    hG hNo14 hAlpha hLow hGrade hH hSpokes hyH hy9 hy5 huH hyu huGrade,?_,?_⟩
  · intro hLocal
    obtain ⟨hS4,hSsum,_,hN2,_⟩ := thirteen_ten_local_y_actual_row_grade_profile_round4
      hG hNo14 hLow hGrade hy9 hy5 hLocal huH hyu huGrade
    exact ⟨hS4,hSsum,hN2⟩
  · intro hNonlocal
    exact thirteen_ten_nonlocal_y_actual_successor_round4 hG hNo14 hAlpha hLow hGrade hy9 hy5 hNonlocal

#print axioms thirteen_ten_five_spoke_given_mate_actual_successor_round4
end
end Erdos151.Order67.ElevenHighThirteen
