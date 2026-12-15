import Order67G11TwentyThreeReduction
import Order67G11TwentyThreeCases
import Order67G11FlowCover
import Order67G11TwentyTwo

/-! The twenty-three-high cutoff, using proved child prices, the
physical deletion recurrence and the certified cover of initial states. -/
namespace Erdos151.Order67
open Finset SimpleGraph G11Core
open scoped Classical

namespace G11.TwentyThree
open Generalisation12.Luna

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23) : False := by
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨ne,bound⟩ := one_requirement Flow.all_covered G X h4 cap hc
  have hx : (Band.heavySet G).card ≤ 23 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  have close {r : Requirement} (ok : Covered r) (req : Satisfied G X r) : False := by
    obtain ⟨T,valid,neg⟩ := ok _ hx
    exact exclude G X h4 cap hc ne valid req neg
  rcases bound with ha|hc'|hd|he
  · exact close coversA ha
  · exact close coversC hc'
  · exact close coversD hd
  · exact close coversE he

#print axioms exclude67
end G11.TwentyThree

theorem safe_fourteen_of_at_most_twenty_three_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 23) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.TwentyThree.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_twenty_two_high h4 (by omega)

theorem transversal_of_at_most_twenty_three_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 23) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_three_high h4 hc)

#check safe_fourteen_of_at_most_twenty_three_high
#check transversal_of_at_most_twenty_three_high
#print axioms safe_fourteen_of_at_most_twenty_three_high
#print axioms transversal_of_at_most_twenty_three_high
end Erdos151.Order67
