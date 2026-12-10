import Order67ThirteenHighTwelveElevenThreeNoOneNewHigh

/-! Every maximum successor selects exactly two new highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_successor_selects_exactly_two_new_highs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    ((J ∩ H) \ bareRow G u).card = 2 := by
  let N := (J ∩ H) \ bareRow G u
  change N.card = 2
  have hCount := rank_twelve_eleven_three_successor_new_high_count c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  change 1 ≤ N.card ∧ N.card ≤ 2 ∧ _ at hCount
  by_contra hn
  have hAtMost : N.card ≤ 1 := by omega
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < N.card)
  have hqJ := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqB := (mem_sdiff.mp hq).2
  exact rank_twelve_eleven_three_no_one_new_high_successor c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hAtMost hqJ hqH hqB

#print axioms rank_twelve_eleven_three_successor_selects_exactly_two_new_highs
end Erdos151.Order67
