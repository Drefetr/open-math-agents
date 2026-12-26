import Cap18Gate
import WitnessProject

/-! An unconditional exclusion at order 134 and its hereditary consequence. -/
namespace Erdos151.Cap18
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

theorem no_cap18_134 {G : SimpleGraph (Fin 134)}
    (h4 : G.CliqueFree 4) (cap : graphCap G 18) : False := by
  exact no_cap18_134_of_floors (fun _ h => project_intrinsic16 h4 h) h4 cap

theorem no_cap18_of_134_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 134 ≤ n) (h4 : G.CliqueFree 4) : ¬ graphCap G 18 :=
  lift_exclusion lo no_cap18_134 h4

theorem safe_nineteen_of_134_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 134 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S : Finset (Fin n), 19 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := no_cap18_of_134_le lo h4
  rw [graphCap_iff_order67Cap] at h
  push Not at h
  obtain ⟨S,safe,large⟩ := h
  exact ⟨S,large,safe⟩

#print axioms no_cap18_134
#print axioms no_cap18_of_134_le
#print axioms safe_nineteen_of_134_le

end Erdos151.Cap18
