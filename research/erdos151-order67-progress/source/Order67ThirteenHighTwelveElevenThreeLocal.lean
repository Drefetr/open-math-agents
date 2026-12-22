import Order67ThirteenHighTwelveElevenThreeNoTwoNewHigh

/-! Every (11,3) bare eleven-row is local at rank twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_bare_row_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3) :
    OrdinaryLocal G (bareRow G u) := by
  by_contra hNot
  have hB : G.IsIndepSet (bareRow G u) := bare_row_independent u
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
  have hCount := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < ((J ∩ H) \ bareRow G u).card)
  have hqJ := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqB := (mem_sdiff.mp hq).2
  exact rank_twelve_eleven_three_no_two_new_high_successor c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB

#print axioms rank_twelve_eleven_three_bare_row_local
end Erdos151.Order67
