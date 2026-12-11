import Order67ThirteenHighTwelveNoEightNineASevenExteriorOtherProfiles

/-! Six-spoke non-P highs have one of two exact high-contact profiles. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_seven_exterior_six_spoke_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hyH : y ∈ H) (hyx : y ≠ x) (hyp : y ≠ p) (hy6 : spokes G H y = 6) :
    (bareDegree G y = 8 ∧ bareContacts G H y = 2) ∨
      (bareDegree G y = 9 ∧ bareContacts G H y = 3) := by
  have hGrades := (rank_twelve_no_eight_nine_a_seven_exterior_other_high_profiles c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA).2 y hyH hyx hyp hy6
  have hCut := (bare_row_cut (G := G) (H := H) y).1
  have hEq : bareContacts G H y = (bareRow G y ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext w; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
  rcases hGrades with h8 | h9
  . left; omega
  . right; omega

#print axioms rank_twelve_no_eight_nine_a_seven_exterior_six_spoke_profiles
end Erdos151.Order67
