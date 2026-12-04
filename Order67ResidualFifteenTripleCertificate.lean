import Order67ResidualFifteenTripleS211
import Order67ResidualFifteenTripleS215
import Order67ResidualFifteenTripleS243

/-! The fifteen-vertex density bound from the checked independent-triple cuts. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 100000 in
theorem residual_fifteen_triple_cut_exclusion : ResidualFifteenTripleCutExclusion := by
  simp only [ResidualFifteenTripleCutExclusion, ResidualRootTripleCutExclusion]
  intro iS iN hS hN masks model hCols hWidth
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact residual_fifteen_triple_cuts_211 iN hN model hCols hWidth
  · exact residual_fifteen_triple_cuts_215 iN hN model hCols hWidth
  · exact residual_fifteen_triple_cuts_243 iN hN model hCols hWidth

theorem residual_fifteen_edges_ge_49 {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 49 ≤ G.edgeFinset.card :=
  residual_fifteen_edges_ge_49_of_checked_triple_cuts hG hGc residual_fifteen_triple_cut_exclusion

end Erdos151.Order67
