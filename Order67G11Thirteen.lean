import Order67G11Bounds
import Order67Generalisation12Wide

/-! The original order-67 safe set and transversal statements. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open Generalisation12.Luna (ReducedRows)
open scoped Classical

theorem G11.wide_rows : ReducedRows wideStage67 55 60 := by
  intro V _ _ L _ _ cls _ lo hi _
  have price := (G11.table12_sound L cls.1 cls.2.1 cls.2.2.1 (fun v => (cls.2.2.2 v).trans (by decide))).2
  refine le_trans ?_ price
  generalize Fintype.card V = n at lo hi ⊢
  interval_cases n <;> decide +kernel

theorem safe_fourteen_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Erdos151.Order67.Safe G T :=
  safe_fourteen_thirteen_high_wide G11.wide_rows h4 hc

theorem transversal_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  transversal_thirteen_high_wide G11.wide_rows h4 hc

#print axioms G11.wide_rows
#check safe_fourteen_of_at_most_thirteen_high
#check transversal_of_at_most_thirteen_high
#print axioms safe_fourteen_of_at_most_thirteen_high
#print axioms transversal_of_at_most_thirteen_high
end Erdos151.Order67
