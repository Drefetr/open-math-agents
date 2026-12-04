import Order67ResidualRootCuts12S40
import Order67ResidualRootCuts12S46
import Order67ResidualRootCuts12S55
import Order67ResidualRootCuts12S56
import Order67ResidualRootCuts12S57
import Order67ResidualRootCuts12S63
import Order67ResidualRootCuts12S70
import Order67ResidualRootCuts12S76
import Order67ResidualRootCuts12S88
import Order67ResidualRootCuts13S211
import Order67ResidualRootCuts13S215
import Order67ResidualRootCuts13S243
import Order67ResidualRootCuts14S211
import Order67ResidualRootCuts14S215
import Order67ResidualRootCuts14S243
import Order67ResidualRootCuts15S211
import Order67ResidualRootCuts15S215
import Order67ResidualRootCuts15S243

/-! Compose the checked cuts for each residual order. -/
namespace Erdos151.Order67

theorem residual_root_cut_coverage_12 (iS : Fin 107) (iN : Fin 7)
    (hS : iS.val ∈ residualAtlasGood7) (hN : iN.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_12_40 iN hN model pairWidth
  · exact residual_root_cuts_12_46 iN hN model pairWidth
  · exact residual_root_cuts_12_55 iN hN model pairWidth
  · exact residual_root_cuts_12_56 iN hN model pairWidth
  · exact residual_root_cuts_12_57 iN hN model pairWidth
  · exact residual_root_cuts_12_63 iN hN model pairWidth
  · exact residual_root_cuts_12_70 iN hN model pairWidth
  · exact residual_root_cuts_12_76 iN hN model pairWidth
  · exact residual_root_cuts_12_88 iN hN model pairWidth

theorem residual_root_cut_coverage_13 (iS : Fin 410) (iN : Fin 7)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_13_211 iN hN model pairWidth
  · exact residual_root_cuts_13_215 iN hN model pairWidth
  · exact residual_root_cuts_13_243 iN hN model pairWidth

theorem residual_root_cut_coverage_14 (iS : Fin 410) (iN : Fin 14)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_14_211 iN hN model pairWidth
  · exact residual_root_cuts_14_215 iN hN model pairWidth
  · exact residual_root_cuts_14_243 iN hN model pairWidth

theorem residual_root_cut_coverage_15 (iS : Fin 410) (iN : Fin 38)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 46) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_15_211 iN hN model pairWidth
  · exact residual_root_cuts_15_215 iN hN model pairWidth
  · exact residual_root_cuts_15_243 iN hN model pairWidth

end Erdos151.Order67
