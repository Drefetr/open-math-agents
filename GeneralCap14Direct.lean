import GeneralCap14Endpoint
import GeneralCap14Width

/-!
Exclusion at the literal safe-set cap 14.

For every order at least 85 a K₄-free graph with all safe sets of
size at most fourteen admits a good edge colouring of its marked graph.
The Ramsey threshold enters only in the corollaries.
-/

namespace Erdos151.GeneralLower.PaidDeletion

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)}

namespace DirectBand

/-- The upper and lower prices evaluate the same actual deletion walk. -/
theorem exclude (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (bad : ¬ Colourable G) : False := by
  obtain ⟨k,P,p,a,w,good,size,energy,paid⟩ := paid_walk h4 cap bad
  obtain ⟨Q,q⟩ := positive_witness (show 0 < supportSize G by omega)
  have hi := order_upper h4 cap q
  have depth := energy_upper lo h4 cap q
  have lower := endpoint_lower lo hi cap (show k ≤ 4 by omega) w good paid
  exact (not_lt_of_ge lower) (width_upper lo h4 cap q size energy)

end DirectBand

/-- No noncolourable host at the literal cap. No equality involving
the unknown Ramsey threshold is required. -/
theorem colourable_of_cap14 (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) : Colourable G :=
  Classical.byContradiction (DirectBand.exclude lo h4 cap)

/-- This also rules out every individual witness under the same ambient
hypotheses. It gives no intrinsic witness-order or density bound. -/
theorem no_witness_of_cap14 (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (Q : SimpleGraph (Fin n)) : ¬ Witness G Q := by
  intro w
  obtain ⟨c,sym,good⟩ := colourable_of_cap14 lo h4 cap
  exact w.2.1 ⟨c,sym,fun x y z xy yz zx => good x y z (w.1 xy) (w.1 yz) (w.1 zx)⟩

/-- At the actual cap, the reduction, signing and contact inputs are
all unnecessary. -/
theorem reduced_cap14_band_excluded_direct (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap14 : safeSetCap n = 14) (cap : graphCap G (safeSetCap n)) : False := by
  have bad := not_colourable_of_cap (by unfold safeSetCap at cap14; omega) cap
  rw [cap14] at cap
  exact DirectBand.exclude lo h4 cap bad

theorem noObstruction_of_cap_le_fourteen (lo : 85 ≤ n) (cap : safeSetCap n ≤ 14) :
    NoObstruction n := by
  intro G h4 capped bad
  exact DirectBand.exclude lo h4 (fun T h => (capped.2 T h).trans cap) bad

theorem noObstruction_cap14_band (lo : 85 ≤ n) (_hi : n ≤ 97)
    (cap14 : safeSetCap n = 14) : NoObstruction n :=
  noObstruction_of_cap_le_fourteen lo cap14.le

/-- An unconditional truncated safe-set bound. When H n is larger
than fifteen, the full target still requires a larger safe set. -/
theorem safe_min_fifteen (lo : 85 ≤ n) (h4 : G.CliqueFree 4) :
    ∃ S, min 15 (H n) ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  by_cases cap : graphCap G 14
  · obtain ⟨S,size,safe⟩ := safe_of_colourable (colourable_of_cap14 lo h4 cap)
    exact ⟨S,by omega,safe⟩
  rw [graphCap_iff_order67Cap] at cap
  push Not at cap
  obtain ⟨S,safe,large⟩ := cap
  exact ⟨S,by omega,safe⟩

theorem transversal_min_fifteen (lo : 85 ≤ n) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - min 15 (H n) :=
  (Order67.exists_safe_iff_transversal_le h4 (by omega : min 15 (H n) ≤ n)).mp
    (safe_min_fifteen lo h4)

theorem safe_cap14_band (lo : 85 ≤ n) (hi : n ≤ 97)
    (cap14 : safeSetCap n = 14) (h4 : G.CliqueFree 4) :
    ∃ S, H n ≤ S.card ∧ Erdos151.Order67.Safe G S :=
  safe_of_exclusion h4 (noObstruction_cap14_band lo hi cap14 G)

theorem transversal_cap14_band (lo : 85 ≤ n) (_hi : n ≤ 97)
    (cap14 : safeSetCap n = 14) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - H n := by
  simpa only [min_eq_right (by unfold safeSetCap at cap14; omega : H n ≤ 15)]
    using transversal_min_fifteen lo h4

end Erdos151.GeneralLower.PaidDeletion
