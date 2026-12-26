import Gate147
import Compute147

/-! Cap 19 at 147. The only compiler-assisted proof is checked147. -/
namespace Erdos151.Cap19
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem no_cap19_147 {G : SimpleGraph (Fin 147)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 19) : False :=
  no_cap19_of_covered covered147 h4 cap

theorem no_cap19_of_147_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 147 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 19 :=
  Erdos151.Cap18.lift_exclusion lo no_cap19_147 h4

theorem twenty {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 147 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 20 ≤ S.card ∧ Erdos151.Order67.Safe G S :=
  twenty_of_check checked147 lo h4

#print axioms no_cap19_147
#print axioms no_cap19_of_147_le
#print axioms twenty
end
end Erdos151.Cap19
