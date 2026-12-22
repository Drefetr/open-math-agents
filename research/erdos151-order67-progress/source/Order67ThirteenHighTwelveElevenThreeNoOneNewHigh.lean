import Order67ThirteenHighTwelveElevenThreeNoTenFourOmission

/-! Exclusion of the one-new-high maximum successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_no_one_new_high_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) : False := by
  obtain ⟨w, hw, hwGrade⟩ := rank_twelve_eleven_three_one_new_high_exists_large_omission c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB
  have hwW := (mem_sdiff.mp hw).1
  have hwJ := (mem_sdiff.mp hw).2
  have hProfile := rank_twelve_eleven_three_one_new_high_large_omission_ten_four_or_five c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hwGrade
  rcases hProfile.2 with hw4 | hw5
  · exact rank_twelve_eleven_three_one_new_high_no_ten_four_omission c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hProfile.1 hw4
  · exact rank_twelve_eleven_three_one_new_high_no_ten_five_omission c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hProfile.1 hw5

#print axioms rank_twelve_eleven_three_no_one_new_high_successor
end Erdos151.Order67
