import Order67ThirteenHighTenSelectedMateNonlocalSevenRound4
import Order67ThirteenHighTenNineSixPurity
/-! Construct grade-nine spoke purity from actual spoke profiles and low mates. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_row_pure_nines_of_spoke_mates_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    {y : Fin 67}
    (hCover : ∀ x ∈ bareRow G y ∩ H, bareDegree G x = 9 →
      spokes G H x = 6 ∨ (spokes G H x = 5 ∧ ∃ t ∈ H, bareDegree G t ≤ 8 ∧ Bare G x t)) :
    ∀ x ∈ bareRow G y ∩ H, bareDegree G x = 9 → PureAt G x := by
  intro x hx hx9
  rcases hCover x hx hx9 with hx6 | ⟨hx5,t,htH,htSmall,hxt⟩
  · exact thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade hx9 hx6
  · exact thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
      hG hNo14 hAlpha hLow hGrade hH hSp (mem_inter.mp hx).2 hx9 hx5 htH hxt htSmall
#print axioms thirteen_ten_selected_row_pure_nines_of_spoke_mates_round4
end
end Erdos151.Order67.ElevenHighThirteen
