import Order67Generalisation12Conditional

/-! Alternative reductions covering the extra orders of the elementary G11 tables.
Neither theorem assumes a published numerical input or the truth of a replay.
The smaller graph bounds themselves are explicit hypotheses. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open scoped Classical
open Generalisation12.Luna (Ceiling ReducedRows weightedRows_of_reduced wide_exclude67)

theorem safe_fourteen_thirteen_high_wide
    (floors : ReducedRows wideStage67 55 60)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_of_degree_ten_case h4 hc fun cap hb =>
    wide_exclude67 (weightedRows_of_reduced floors) G h4 cap hc hb

theorem transversal_thirteen_high_wide
    (floors : ReducedRows wideStage67 55 60)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_thirteen_high_wide floors h4 hc)

#check safe_fourteen_thirteen_high_wide
#check transversal_thirteen_high_wide
#print axioms Generalisation12.Luna.ceiling59_of_wide
#print axioms safe_fourteen_thirteen_high_wide
#print axioms transversal_thirteen_high_wide
end Erdos151.Order67
