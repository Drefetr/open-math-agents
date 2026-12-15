import Order67G11DoubleExact
import Order67G11TwentyFive

/-! Allow two vertices with eleven or more bare neighbours. -/
namespace Erdos151.Order67
open SimpleGraph
open scoped Classical

theorem safe_fourteen_of_at_most_twenty_six_high_two_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 2) : ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_cases small : highCount G ≤ 25
  · exact safe_fourteen_of_at_most_twenty_five_high h4 small
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
  exact G11.Double.exclude26 G h4 cap (by omega) he

theorem transversal_of_at_most_twenty_six_high_two_heavy
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 26)
    (he : (G11.Band.heavySet G).card ≤ 2) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_six_high_two_heavy h4 hc he)

#check safe_fourteen_of_at_most_twenty_six_high_two_heavy
#check transversal_of_at_most_twenty_six_high_two_heavy
#print axioms safe_fourteen_of_at_most_twenty_six_high_two_heavy
#print axioms transversal_of_at_most_twenty_six_high_two_heavy
end Erdos151.Order67
