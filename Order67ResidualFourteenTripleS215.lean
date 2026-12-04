import Order67ResidualFifteenTripleModel
import Order67ResidualFourteenTripleS215Part1
import Order67ResidualFourteenTripleS215Part2
import Order67ResidualFourteenTripleS215Part3
import Order67ResidualFourteenTripleS215Part4
import Order67ResidualFourteenTripleS215Part5
import Order67ResidualFourteenTripleS215Part6
import Order67ResidualFourteenTripleS215Part7
import Order67ResidualFourteenTripleS215Part8

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem covered3 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[3]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_3) = true := by
  decide +kernel

private theorem covered4 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[4]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_4) = true := by
  decide +kernel

private theorem covered5 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[5]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_5) = true := by
  decide +kernel

private theorem covered7 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[7]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_7) = true := by
  decide +kernel

private theorem covered8 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[8]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_8) = true := by
  decide +kernel

private theorem covered9 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[9]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_9) = true := by
  decide +kernel

private theorem covered10 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[10]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_10) = true := by
  decide +kernel

private theorem covered11 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[11]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_11) = true := by
  decide +kernel

private theorem covered13 :
    (residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[13]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fourteenTripleWitnesses215_13) = true := by
  decide +kernel

theorem residual_fourteen_triple_cuts_215 (iN : Fin 14) (hN : iN.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[]) 40) masks)
    (hCols : ResidualRootTripleColumns 8 5 (atlasLevel5Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 5).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFourteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered3 _ hWidth) fourteen_triple_witnesses_checked_215_3
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered4 _ hWidth) fourteen_triple_witnesses_checked_215_4
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered5 _ hWidth) fourteen_triple_witnesses_checked_215_5
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered7 _ hWidth) fourteen_triple_witnesses_checked_215_7
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered8 _ hWidth) fourteen_triple_witnesses_checked_215_8
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered9 _ hWidth) fourteen_triple_witnesses_checked_215_9
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered10 _ hWidth) fourteen_triple_witnesses_checked_215_10
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered11 _ hWidth) fourteen_triple_witnesses_checked_215_11
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered13 _ hWidth) fourteen_triple_witnesses_checked_215_13

end Erdos151.Order67
