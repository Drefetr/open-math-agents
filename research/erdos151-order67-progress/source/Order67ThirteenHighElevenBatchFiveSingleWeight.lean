import Mathlib

/-!
Uncompiled draft for proofs/RankElevenBounds.md.
The bounds on the actual grade, the local counts and the validity of the
per-vertex maxima must come from the graph. No oracle is called here.
-/
namespace Erdos151.Order67.RankElevenSingle
open Finset
variable {V : Type*}

/-- Scalar compression for any finite support. Here a is bare grade minus
five, d is adjusted ordinary degree minus thirteen, and W majorises the
grade-dependent score at every vertex. -/
theorem single_weight {S : Finset V} {a d W : V → ℤ} {X Y : ℤ}
    (ha : X ≤ ∑ v ∈ S, a v) (hd : Y ≤ ∑ v ∈ S, d v)
    (hw : ∀ v ∈ S, 11 * a v + 3 * d v ≤ W v) :
    11 * X + 3 * Y ≤ ∑ v ∈ S, W v := by
  have h := sum_le_sum hw
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith only [ha, hd, h]

/-- An ordinary ten successor that cannot grow must have at least five
selected highs. The old root already incurs at least six excess. -/
theorem successor_width {s raw : ℕ}
    (hraw : raw ≤ 50 + 4 * s) (heff : 63 + 6 ≤ raw) :
    5 ≤ s := by omega

/-- A failure of the eleven-support test must be proved before treating
all successors at ten as local. A private independent triple alone
would retain eight contacts and have width at most six. -/
theorem no_private_triple {s raw : ℕ}
    (hs : s ≤ 6) (hr : raw ≤ 55 + 4 * s)
    (he : 74 + 6 ≤ raw) : False := by omega

/-- Each gain occupies three available highs. -/
theorem three_pure_impossible {gains priv : ℕ}
    (halloc : 3 * gains ≤ 8)
    (hcap : priv ≤ 3 + 12 + gains)
    (hcount : 2 * 58 + 7 ≤ priv + 6 * 13 + 3 * 9) :
    False := by omega

theorem old_eight_required_degree {d priv : ℕ}
    (hcap : priv ≤ 1 + 1 + 2 + 12)
    (hcount : 2 * 58 + 7 ≤ priv + 6 * 13 + 2 * 9 + d) :
    11 ≤ d := by omega

#print axioms single_weight
#print axioms successor_width
#print axioms no_private_triple
#print axioms three_pure_impossible
#print axioms old_eight_required_degree

end Erdos151.Order67.RankElevenSingle
