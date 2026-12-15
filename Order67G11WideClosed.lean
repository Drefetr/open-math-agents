import Order67G11Ceilings
import Order67Generalisation12Wide

/-! Also discharge the earlier six-floor interface without a remaining
premise. The rank-free endpoints live in Order67G11Thirteen. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open Generalisation12.Luna (ReducedRows)
open scoped Classical

theorem G11.wide_rows : ReducedRows wideStage67 55 60 := by
  intro V _ _ L _ _ cls _ lo hi small
  exact G11.wide_weighted L cls lo hi small

theorem safe_fourteen_thirteen_high_via_wide
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_thirteen_high_wide G11.wide_rows h4 hc

theorem transversal_thirteen_high_via_wide
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  transversal_thirteen_high_wide G11.wide_rows h4 hc

#print axioms G11.wide_rows
#print axioms safe_fourteen_thirteen_high_via_wide
#print axioms transversal_thirteen_high_via_wide
end Erdos151.Order67
