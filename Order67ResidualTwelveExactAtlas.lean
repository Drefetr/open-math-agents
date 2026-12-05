import Order67ResidualTwelveExactAtlasDegree3
import Order67ResidualTwelveExactAtlasDegree4

/-! The checked atlas of tight twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph

theorem residual_twelve_exact_atlas {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 26) :
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (G ≃g B) :=
  residual_twelve_exact_atlas_of_checked_cuts hG hGc hEdges
    residual_twelve_exact_atlas_degree3_covered residual_twelve_exact_atlas_degree4_covered

end Erdos151.Order67
