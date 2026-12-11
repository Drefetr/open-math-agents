import Order67ThirteenHighElevenZeroGradeEight
import Order67ThirteenHighElevenOneUnconditional

/-! Every rank-eleven counterexample requires a high vertex of bare degree at least nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_exists_high_grade_at_least_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    ∃ u ∈ H, 9 ≤ bareDegree G u := by
  by_contra! hn
  have hEmpty := rank_eleven_eight_spoke_highs_empty c hH hAlpha
  apply rank_eleven_grade_eight_impossible c hH hAlpha (fun x hx => by have := hn x hx; omega)
  intro u hu
  have h := c.spokesCap u hu
  by_contra! hs
  have hu8 : spokes G H u = 8 := by omega
  have hm : u ∈ isolates G H := mem_filter.mpr ⟨hu,hu8⟩
  rw [hEmpty] at hm
  exact notMem_empty _ hm

#print axioms rank_eleven_exists_high_grade_at_least_nine
end Erdos151.Order67
