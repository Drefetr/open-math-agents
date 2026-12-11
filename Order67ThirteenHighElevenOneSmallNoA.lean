import Order67ThirteenHighElevenOneSmallATenFivePair
import Order67ThirteenHighElevenOneSmallTenFiveNoSuccessor

/-! A grade-eleven hub with at most three low spokes has no (9,7) high bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_small_star_no_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p ≤ 3) (huS : u ∈ H.filter (Bare G p))
    (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) : False := by
  obtain ⟨hpEq,q,hq,w,hw,hqw,hMiss,hq10,hq5,hw10,hw5⟩ :=
    rank_eleven_one_eight_small_star_a_forces_ten_five_pair c hH hAlpha hOne hp hp11 hp3 huS hu9 hu7
  have hNot := rank_eleven_one_eight_small_star_ten_five_not_local c hH hAlpha hOne
    hp hp11 hp3 hq hw hqw hMiss hq10 hq5
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step (TwelveHighUpper.bare_row_independent q) hNot
  have hChain : EnlargementChain (ManyHigh.bareRow G q) J 1 := .step hStep.size hStep.lost (.refl J)
  exact rank_eleven_one_eight_small_star_ten_five_no_successor c hH hAlpha hOne
    hp hp11 hpEq hq hw hqw hMiss hq10 hq5 hw10 hw5 hJ hChain

#print axioms rank_eleven_one_eight_small_star_no_a
end Erdos151.Order67
