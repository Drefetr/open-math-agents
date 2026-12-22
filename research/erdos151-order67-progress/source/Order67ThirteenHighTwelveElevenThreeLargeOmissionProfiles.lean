import Order67ThirteenHighTwelveElevenThreeNoElevenFourOmission

/-! The only large omitted profiles in the one-new-high branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_large_omission_ten_four_or_five
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hwGrade : 10 ≤ bareDegree G w) :
    bareDegree G w = 10 ∧ (spokes G H w = 4 ∨ spokes G H w = 5) := by
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hProf := rank_twelve_eleven_three_one_new_high_large_omission_profile c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwH (ne_of_mem_erase hwW) hwB hwJ hwGrade
  rcases hProf with h | h
  · exact False.elim (rank_twelve_eleven_three_one_new_high_no_eleven_four_omission c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ h.1 h.2)
  · exact h

#print axioms rank_twelve_eleven_three_one_new_high_large_omission_ten_four_or_five
end Erdos151.Order67
