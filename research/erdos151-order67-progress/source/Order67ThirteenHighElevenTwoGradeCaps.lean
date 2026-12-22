import Order67ThirteenHighElevenTwoElevenTwoOrThree
import Order67ThirteenHighElevenTwoElevenStarFinish
import Order67ThirteenHighElevenTwoTenSixFinish

/-! Grade at most ten and at most five spokes at grade ten with two isolates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_grade_caps
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) :
    (∀ x ∈ H, bareDegree G x ≤ 10) ∧
      ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5 := by
  have hTen (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_contra! h
    have h11 : bareDegree G x = 11 := by omega
    have h1 := rank_eleven_two_eights_grade_eleven_one_spoke c hH hAlpha hTwo hx h11
    exact rank_eleven_two_eights_grade_eleven_full_star_impossible c hH hAlpha hTwo hx h11 h1
  refine ⟨hTen,?_⟩
  intro x hx h10
  have h6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hx h10
  by_contra! h
  exact rank_eleven_two_eights_no_ten_six_of_grade_cap c hH hAlpha hTwo hTen hx h10 (by omega)

#print axioms rank_eleven_two_eights_grade_caps
end Erdos151.Order67
