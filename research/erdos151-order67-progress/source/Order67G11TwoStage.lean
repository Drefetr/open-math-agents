import Order67G11Ceilings
import Order67G11StageRows
import Order67Generalisation12Conditional

/-! Discharge the two-stage physical argument through its exact graph
interface. No row, population or order premise remains. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open Generalisation12.Luna (Ceiling)
open scoped Classical

theorem G11.two_stage_ceiling59 : Ceiling 12 59 :=
  Generalisation12.Luna.ceiling59 G11.ceiling52 G11.raw_rows60

theorem G11.two_stage_exclude67
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ 13)
    (hc : highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False :=
  Generalisation12.Luna.exclude67 G11.two_stage_ceiling59 G11.raw_rows67 G h4 cap hc hb

theorem safe_fourteen_thirteen_high_via_two_stage
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_thirteen_high_two_stage G11.ceiling52 G11.raw_rows60 G11.raw_rows67 h4 hc

theorem transversal_thirteen_high_via_two_stage
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  transversal_thirteen_high_two_stage G11.ceiling52 G11.raw_rows60 G11.raw_rows67 h4 hc

#print axioms G11.two_stage_ceiling59
#print axioms G11.two_stage_exclude67
#print axioms safe_fourteen_thirteen_high_via_two_stage
#print axioms transversal_thirteen_high_via_two_stage
end Erdos151.Order67
