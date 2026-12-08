import ResidualCoreExclusionCertified
import Order61DeletionCount

/-!
# Threshold-13 arithmetic at orders 61--63

The certified residual cap `n ≤ r + 8` (with `r = 28`) becomes `n ≤ 36`.
Combining it with the star-deletion charge bound of `Order61DeletionCount`
excludes a 33-vertex remainder and, at orders 62 and 63, any remainder obtained
by deleting at most 25 vertices.
-/

namespace Erdos151.Order61

/-- The certified residual order bound at the threshold-13 Ramsey input. -/
theorem residual_order_le_thirty_six_certified {W : Type*} {n : ℕ}
    (G : SimpleGraph W) (emb : Fin n ↪ W) (hG : G.CliqueFree 4)
    (hNoNine : ∀ S, Erdos151.Residual.AmbientSafe G emb S → S.card ≤ 8)
    (hRamsey : Erdos151.Residual.RamseyEightOn 28) : n ≤ 36 := by
  have := Erdos151.Residual.residual_order_le_certified G emb hG hNoNine hRamsey
  omega

/-- A 33-vertex remainder is too small: at order at least 61, deleting at most
25 vertices leaves at least 36 vertices. -/
theorem thirty_three_remainder_impossible {n charge : ℕ} (hn : 61 ≤ n)
    (hcharge : charge ≤ 25) (hrem : n - charge = 33) : False := by
  omega

/-- At orders 62 and 63, deleting at most 25 vertices leaves more than the
`r + 8 = 36` certified residual cap. -/
theorem residual_order_exceeds_thirty_six {n charge r : ℕ} (hn : 62 ≤ n)
    (hcharge : charge ≤ 25) (hr : r = 28) : r + 8 < n - charge := by
  omega

/-- No ambient-safe-nine-free residual of order `n - charge` can be certified
at orders 62 and 63 when the star argument charges at most 25 vertices. -/
theorem no_certified_residual_of_charge {W : Type*} {n : ℕ} (hn : 62 ≤ n)
    (charge : ℕ) (hcharge : charge ≤ 25)
    (G : SimpleGraph W) (emb : Fin (n - charge) ↪ W) (hG : G.CliqueFree 4)
    (hNoNine : ∀ S, Erdos151.Residual.AmbientSafe G emb S → S.card ≤ 8)
    (hRamsey : Erdos151.Residual.RamseyEightOn 28) : False := by
  have hcap := residual_order_le_thirty_six_certified G emb hG hNoNine hRamsey
  have hgt := residual_order_exceeds_thirty_six (r := 28) hn hcharge rfl
  omega

end Erdos151.Order61
