import Order67ResidualRootCuts15S211Stronger
import Order67ResidualRootCuts15S215Stronger
import Order67ResidualRootCuts15S243Stronger

/-! Compose the checked cuts for each residual order. -/
namespace Erdos151.Order67

theorem residual_root_cut_coverage_15stronger (iS : Fin 410) (iN : Fin 38)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 47) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_15_211stronger iN hN model pairWidth
  · exact residual_root_cuts_15_215stronger iN hN model pairWidth
  · exact residual_root_cuts_15_243stronger iN hN model pairWidth

end Erdos151.Order67
