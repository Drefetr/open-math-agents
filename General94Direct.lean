import Cap94.Gate
import GeneralCap15Direct

/-!
# Cap fifteen from order 94

The order-94 proof uses only K₄-freeness and the literal safe-set cap.
For larger orders the earlier direct theorem applies unchanged.
-/
namespace Erdos151.GeneralLower.PaidDeletion

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem colourable_of_cap15_94 {F : SimpleGraph (Fin 94)} (free : F.CliqueFree 4)
    (cap : graphCap F 15) : Erdos151.General.Colourable F := by
  by_contra bad
  exact DirectBand.At94.exclude free cap bad

theorem colourable_of_cap15_from_94 (lo : 94 ≤ n) (free : G.CliqueFree 4)
    (cap : graphCap G 15) : Erdos151.General.Colourable G := by
  rcases lo.eq_or_lt with rfl | lt
  · exact colourable_of_cap15_94 free cap
  exact colourable_of_cap15 lt free cap

theorem noObstruction_of_cap_le_fifteen_from_94 (lo : 94 ≤ n) (small : safeSetCap n ≤ 15) :
    NoObstruction n := by
  intro F free cap bad
  exact bad (colourable_of_cap15_from_94 lo free (fun T h => (cap.2 T h).trans small))

theorem safe_min_sixteen_from_94 (lo : 94 ≤ n) (free : G.CliqueFree 4) :
    ∃ S, min 16 (H n) ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  by_cases cap : graphCap G 15
  · obtain ⟨S,size,safe⟩ := safe_of_colourable (colourable_of_cap15_from_94 lo free cap)
    exact ⟨S,by omega,safe⟩
  rw [graphCap_iff_order67Cap] at cap
  push Not at cap
  obtain ⟨S,safe,large⟩ := cap
  exact ⟨S,by omega,safe⟩

theorem transversal_min_sixteen_from_94 (lo : 94 ≤ n) (free : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 16 (H n) :=
  (Order67.exists_safe_iff_transversal_le free (by omega : min 16 (H n) ≤ n)).mp
    (safe_min_sixteen_from_94 lo free)

theorem transversal_of_H_le_sixteen_from_94 (lo : 94 ≤ n) (small : H n ≤ 16)
    (free : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - H n := by
  simpa only [min_eq_right small] using transversal_min_sixteen_from_94 lo free

end Erdos151.GeneralLower.PaidDeletion
