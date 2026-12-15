import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Arithmetic core of the G12 global score assembly.

The G12 population bound uses the local decomposition
`z_v = 2 r_v + 200 C_v + 700 D_v + 5600 E_v`
(the `a=2`, `c=2`, `g=7`, `ell=28` stage coefficients).  If the root scores
`r` are nonnegative in sum, the global inequalities `∑ C ≥ -2H(H-1)` and
`∑ D ≥ -2H(H-1)` hold, and `∑ E = 0`, then

`0 ≤ ∑ z + 3600 H(H-1)`.

This isolates the three graph-counting inequalities from the stage table and
the numerical population scan. -/

namespace Erdos151.Order67.G12
open Finset

/-- The global arithmetic consequence of the three G12 score inequalities. -/
theorem g12_global_nonneg_of_score_bounds {n : ℕ} {H : ℕ}
    (r C D E z : Fin n → Int)
    (hR : 0 ≤ ∑ v, r v)
    (hC : -2 * (H : Int) * ((H : Int) - 1) ≤ ∑ v, C v)
    (hD : -2 * (H : Int) * ((H : Int) - 1) ≤ ∑ v, D v)
    (hE : (∑ v, E v) = 0)
    (hz : ∀ v, z v = 2 * r v + 200 * C v + 700 * D v + 5600 * E v) :
    0 ≤ (∑ v, z v) + 3600 * (H : Int) * ((H : Int) - 1) := by
  classical
  have hsum : (∑ v, z v) =
      2 * (∑ v, r v) + 200 * (∑ v, C v) + 700 * (∑ v, D v) +
        5600 * ∑ v, E v := by
    calc
      (∑ v, z v) = ∑ v, (2 * r v + 200 * C v + 700 * D v + 5600 * E v) :=
        sum_congr rfl (fun v _ => hz v)
      _ = 2 * (∑ v, r v) + 200 * (∑ v, C v) + 700 * (∑ v, D v) +
            5600 * ∑ v, E v := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : 0 ≤ (H : Int) * ((H : Int) - 1) := by
    have hnat : (H : Int) * ((H : Int) - 1) = ((H * (H - 1) : ℕ) : Int) := by
      cases H with
      | zero => simp
      | succ k => push_cast; ring
    rw [hnat]
    positivity
  rw [hsum, hE]
  nlinarith

#print axioms g12_global_nonneg_of_score_bounds
end Erdos151.Order67.G12
