import Order67ThirteenHighTwelveElevenThreeTenFourExclusiveCount

/-! Exclusion of the remaining (10,4) omission. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_no_ten_four_omission
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4) : False := by
  let S := bareRow G u ∩ H
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have hqS : q ∉ S := fun h => hqB (mem_inter.mp h).1
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hExclusive : ∀ z ∈ S,
      6 ≤ (((univ \ H).filter (Bare G z)).filter (fun l => bareContacts G H l = 1)).card := by
    intro z hz
    exact rank_twelve_eleven_three_one_new_high_ten_four_six_exclusive_low_spokes c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hz
  exact rank_twelve_eight_six_exclusive_and_seven_spokes_impossible hH hS8 inter_subset_right hqH hqS hq7 hExclusive

#print axioms rank_twelve_eleven_three_one_new_high_no_ten_four_omission
end Erdos151.Order67
