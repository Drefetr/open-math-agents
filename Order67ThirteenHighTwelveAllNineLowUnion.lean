import Mathlib

/-!
Potentially reusable low-incidence inequalities for the order-67 project.
This file is a proof draft. It has no project imports and makes no graph
exclusion claim by itself. The caller must supply the true rows and bounds.

For a finite pool U of lows, d l counts ALL bare incidences to the chosen
high family. The multiplicity m l counts retained incidences only. The
pool may include lows with m l = 0. Off-centre cost is m l * (d l - 1).
-/

namespace Erdos151.Order67.LowUnion

open Finset
variable {V W : Type*}

/-- Swap rows and columns using any weight. Use w=1 for the number retained
and w l = d l - 1 for the off-centre cost. -/
theorem retained_sum [DecidableEq W] {D : Finset V} {U : Finset W}
    {R : V → Finset W} (hR : ∀ v ∈ D, R v ⊆ U) (w : W → ℕ) :
    (∑ v ∈ D, ∑ l ∈ R v, w l) =
      ∑ l ∈ U, (D.filter fun v => l ∈ R v).card * w l := by
  classical
  have hs (v : V) (hv : v ∈ D) : R v = U.filter (fun l => l ∈ R v) := by
    ext l
    exact ⟨fun h => mem_filter.mpr ⟨hR v hv h, h⟩, fun h => (mem_filter.mp h).2⟩
  calc
    _ = ∑ v ∈ D, ∑ l ∈ U, if l ∈ R v then w l else 0 :=
      sum_congr rfl (fun v hv => by rw [← sum_filter, ← hs v hv])
    _ = ∑ l ∈ U, ∑ v ∈ D, if l ∈ R v then w l else 0 := sum_comm
    _ = _ := sum_congr rfl (fun l _ => by rw [← sum_filter, sum_const, smul_eq_mul])

/-- Profile arithmetic. E is a single retained row's off-centre cost over
all highs, s the number of selected highs, u the selected T count.
For an actual probe sum contacts into omitted highs to obtain 2s+u.
The graph bridge to hBal uses d-2 ≤ (d-2)₊ on all thirteen-minus-s
omitted columns after adding r at the root. -/
theorem probe_score {E s u n r F : ℕ}
    (hBal : E + F + 2 * s + u + r ≤ 5 * n + 4 * s + 2 * (13 - s))
    (hs : s ≤ 13) : E + u + r + F ≤ 26 + 5 * n := by
  omega

#print axioms retained_sum
#print axioms probe_score

end Erdos151.Order67.LowUnion
