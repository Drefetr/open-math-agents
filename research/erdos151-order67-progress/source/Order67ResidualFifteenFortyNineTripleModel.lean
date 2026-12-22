import Order67ResidualFifteenTripleCertificate

/-! The remaining 49-edge cuts at order fifteen. -/
namespace Erdos151.Order67

open SimpleGraph

abbrev residualFifteenFortyNineTripleWidths := residualRootTripleDensityWidths 6 49 49

abbrev ResidualFifteenFortyNineTripleCutExclusion :=
  ResidualRootTripleCutExclusion 6 49 49 38 atlasLevel6Rows residualAtlasGood6

theorem residual_fifteen_edges_ge_50_of_checked_triple_cuts {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hCuts : ResidualFifteenFortyNineTripleCutExclusion) :
    50 ≤ G.edgeFinset.card :=
  residual_root_triple_density_of_checked_cuts hG hGc (by decide) (by decide)
    (residual_fifteen_edges_ge_49 hG hGc) atlasLevel6Rows residualAtlasGood6 residual_atlas_cover_6 hCuts

end Erdos151.Order67
