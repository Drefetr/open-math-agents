import Order67ResidualFifteenTripleModel
import Order67ResidualFifteenTripleS243Part1

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem covered9 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[9]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_9) = true := by
  decide +kernel

private theorem covered14 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[14]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_14) = true := by
  decide +kernel

private theorem covered15 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[15]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_15) = true := by
  decide +kernel

private theorem covered16 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[16]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_16) = true := by
  decide +kernel

private theorem covered18 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[18]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_18) = true := by
  decide +kernel

private theorem covered19 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[19]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_19) = true := by
  decide +kernel

private theorem covered20 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[20]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_20) = true := by
  decide +kernel

private theorem covered21 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[21]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_21) = true := by
  decide +kernel

private theorem covered23 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[23]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_23) = true := by
  decide +kernel

private theorem covered24 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[24]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_24) = true := by
  decide +kernel

private theorem covered25 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[25]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_25) = true := by
  decide +kernel

private theorem covered28 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[28]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_28) = true := by
  decide +kernel

private theorem covered31 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[31]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_31) = true := by
  decide +kernel

private theorem covered32 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[32]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_32) = true := by
  decide +kernel

private theorem covered33 :
    (residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[33]?.getD #[])).all
      (fun widths => residualRootTripleWidthCovered widths fifteenTripleWitnesses243_33) = true := by
  decide +kernel

theorem residual_fifteen_triple_cuts_243 (iN : Fin 38) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 48) masks)
    (hCols : ResidualRootTripleColumns 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 6).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFifteenTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered9 _ hWidth) fifteen_triple_witnesses_checked_243_9
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered14 _ hWidth) fifteen_triple_witnesses_checked_243_14
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered15 _ hWidth) fifteen_triple_witnesses_checked_243_15
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered16 _ hWidth) fifteen_triple_witnesses_checked_243_16
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered18 _ hWidth) fifteen_triple_witnesses_checked_243_18
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered19 _ hWidth) fifteen_triple_witnesses_checked_243_19
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered20 _ hWidth) fifteen_triple_witnesses_checked_243_20
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered21 _ hWidth) fifteen_triple_witnesses_checked_243_21
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered23 _ hWidth) fifteen_triple_witnesses_checked_243_23
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered24 _ hWidth) fifteen_triple_witnesses_checked_243_24
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered25 _ hWidth) fifteen_triple_witnesses_checked_243_25
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered28 _ hWidth) fifteen_triple_witnesses_checked_243_28
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered31 _ hWidth) fifteen_triple_witnesses_checked_243_31
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered32 _ hWidth) fifteen_triple_witnesses_checked_243_32
  · exact residual_root_covered_width_witnesses_exclude_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _
      (List.all_eq_true.mp covered33 _ hWidth) fifteen_triple_witnesses_checked_243_33

end Erdos151.Order67
