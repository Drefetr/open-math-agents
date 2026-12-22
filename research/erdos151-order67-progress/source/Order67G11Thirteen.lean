import Order67G11Bounds
import Order67G11Top
import Order67G11TopData

/-! Unconditional safe-set and transversal bounds at order 67.
Both certificates work directly on the original graph with bare degree up to 13. -/
namespace Erdos151.Order67
open Finset SimpleGraph G11
open scoped Classical

theorem safe_fourteen_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact top_exclusion G table31 top13 verified_top13
    (table31_sound.restrict (by decide) le_rfl) h4 cap hc

theorem transversal_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_thirteen_high h4 hc)

theorem safe_fourteen_of_at_most_fourteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 14) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact top_exclusion G table12 top14 verified_top14 table12_sound h4 cap hc

theorem transversal_of_at_most_fourteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 14) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_fourteen_high h4 hc)

#check safe_fourteen_of_at_most_thirteen_high
#check transversal_of_at_most_thirteen_high
#check safe_fourteen_of_at_most_fourteen_high
#check transversal_of_at_most_fourteen_high
#print axioms safe_fourteen_of_at_most_thirteen_high
#print axioms transversal_of_at_most_thirteen_high
#print axioms safe_fourteen_of_at_most_fourteen_high
#print axioms transversal_of_at_most_fourteen_high
end Erdos151.Order67
