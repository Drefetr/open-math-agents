import Order67G11TwentyFiveAssembly
import Order67G11TwentyFiveCases
import Order67G11TwentyFour

/-! The original-graph cutoff at twenty-five high vertices. The finite
covers are exhausted before the safe-set and transversal statements. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

namespace G11.TwentyFive

theorem coverage : ∀ r ∈ alternatives, Covered r := by
  intro r hr
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coversW0
  · exact coversW1
  · exact coversW2
  · exact coversNO0
  · exact coversNO1
  · exact coversNO2
  · exact coversM0
  · exact coversM1
  · exact coversN0
  · exact coversN1
  · exact coversL0
  · exact coversE0

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25) : False :=
  exclude_of_coverage coverage G h4 cap hc

#print axioms coverage
#print axioms exclude67
end G11.TwentyFive

theorem safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.TwentyFive.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_twenty_four_high h4 (by omega)

theorem transversal_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_five_high h4 hc)

#check safe_fourteen_of_at_most_twenty_five_high
#check transversal_of_at_most_twenty_five_high
#print axioms safe_fourteen_of_at_most_twenty_five_high
#print axioms transversal_of_at_most_twenty_five_high
end Erdos151.Order67
