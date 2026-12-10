import Order67ThirteenHighTwelveElevenFourPairCommonD

/-! Two (11,4) hubs are the only grade-eleven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_eleven_four_pair_other_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hxH : x ∈ H) (hxu : x ≠ u) (hxv : x ≠ v) : bareDegree G x ≤ 10 := by
  have hc := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
  by_contra hn
  have hx11 : bareDegree G x = 11 := by omega
  have hs := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
  have hn0 : spokes G H x ≠ 0 := fun he =>
    rank_twelve_no_grade_eleven_zero_spokes c hH hAlpha hSpokes hxH hx11 he
  have hn1 : spokes G H x ≠ 1 := fun he =>
    rank_twelve_no_grade_eleven_one_spoke c hH hAlpha hSpokes hxH hx11 he
  have hn2 : spokes G H x ≠ 2 := fun he =>
    rank_twelve_no_grade_eleven_two_spokes c hH hAlpha hSpokes hxH hx11 he
  have hn3 : spokes G H x ≠ 3 := fun he =>
    rank_twelve_no_grade_eleven_three_spokes c hH hAlpha hSpokes hxH hx11 he
  have hx4 : spokes G H x = 4 := by omega
  exact rank_twelve_no_three_eleven_four_hubs c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4 hxH hxu hxv hx11 hx4

#print axioms rank_twelve_eleven_four_pair_other_grade_le_ten
end Erdos151.Order67
