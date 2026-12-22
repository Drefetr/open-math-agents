import Order67ResidualRootDensity
import Order67ResidualRootCutCoverageStronger

/-! The stronger order-fifteen density input for the nine-anchor argument. -/
namespace Erdos151.Order67

open Finset SimpleGraph

theorem residual_fifteen_edges_ge_48 {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 48 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_6 residual_root_cut_coverage_15stronger

end Erdos151.Order67
