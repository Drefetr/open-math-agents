import Order67ResidualTwelveExactAtlasTwentySevenDegree3
import Order67ResidualTwelveExactAtlasTwentySevenDegree4

/-! Exact atlas coverage for the 27-edge, twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph

theorem residual_twelve_twenty_seven_atlas {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 27) :
    ∃ B ∈ residualTwelveAtlasGraphs eighteenEdge49Far27Labels, Nonempty (G ≃g B) :=
  residual_twelve_twenty_seven_atlas_of_checked_cuts hG hGc hEdges
    residual_twelve_twenty_seven_degree3_covered residual_twelve_twenty_seven_degree4_covered

#print axioms residual_twelve_twenty_seven_atlas

end Erdos151.Order67
