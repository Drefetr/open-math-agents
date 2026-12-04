import Order67ResidualFifteenTripleModel
import Order67ResidualFifteenTripleS215Part1
import Order67ResidualFifteenTripleS215Part2
import Order67ResidualFifteenTripleS215Part3
import Order67ResidualFifteenTripleS215Part4
import Order67ResidualFifteenTripleS215Part5
import Order67ResidualFifteenTripleS215Part6
import Order67ResidualFifteenTripleS215Part7

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem covered9 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[9]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_9) = true := by
  decide +kernel

private theorem covered14 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[14]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_14) = true := by
  decide +kernel

private theorem covered15 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[15]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_15) = true := by
  decide +kernel

private theorem covered16 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[16]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_16) = true := by
  decide +kernel

private theorem covered18 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[18]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_18) = true := by
  decide +kernel

private theorem covered19 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[19]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_19) = true := by
  decide +kernel

private theorem covered20 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[20]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_20) = true := by
  decide +kernel

private theorem covered21 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[21]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_21) = true := by
  decide +kernel

private theorem covered23 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[23]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_23) = true := by
  decide +kernel

private theorem covered24 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[24]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_24) = true := by
  decide +kernel

private theorem covered25 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[25]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_25) = true := by
  decide +kernel

private theorem covered28 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[28]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_28) = true := by
  decide +kernel

private theorem covered31 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[31]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_31) = true := by
  decide +kernel

private theorem covered32 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[32]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_32) = true := by
  decide +kernel

private theorem covered33 :
    (residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[33]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses215_33) = true := by
  decide +kernel

theorem residual_fifteen_triple_cuts_215 (iN : Fin 38) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 48) masks)
    (hCols : ResidualRootTripleColumns 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 6).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFifteenTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered9 _ hWidth) fifteen_triple_witnesses_checked_215_9
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered14 _ hWidth) fifteen_triple_witnesses_checked_215_14
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered15 _ hWidth) fifteen_triple_witnesses_checked_215_15
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered16 _ hWidth) fifteen_triple_witnesses_checked_215_16
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered18 _ hWidth) fifteen_triple_witnesses_checked_215_18
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered19 _ hWidth) fifteen_triple_witnesses_checked_215_19
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered20 _ hWidth) fifteen_triple_witnesses_checked_215_20
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered21 _ hWidth) fifteen_triple_witnesses_checked_215_21
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered23 _ hWidth) fifteen_triple_witnesses_checked_215_23
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered24 _ hWidth) fifteen_triple_witnesses_checked_215_24
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered25 _ hWidth) fifteen_triple_witnesses_checked_215_25
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered28 _ hWidth) fifteen_triple_witnesses_checked_215_28
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered31 _ hWidth) fifteen_triple_witnesses_checked_215_31
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered32 _ hWidth) fifteen_triple_witnesses_checked_215_32
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _
      (List.all_eq_true.mp covered33 _ hWidth) fifteen_triple_witnesses_checked_215_33

end Erdos151.Order67
