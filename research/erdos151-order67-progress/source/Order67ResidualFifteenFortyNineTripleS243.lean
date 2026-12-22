import Order67ResidualFifteenFortyNineTripleModel
import Order67ResidualFifteenFortyNinePermutations0
import Order67ResidualFifteenFortyNinePermutations5
import Order67ResidualFifteenFortyNinePermutations10
import Order67ResidualFifteenFortyNineTripleS243Part1
import Order67ResidualFifteenFortyNineTripleS243Part2

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem combinedChecked9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_9 ++ fifteenFortyNineTripleWitnesses243_9) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_9, fifteen_forty_nine_triple_witnesses_checked_243_9, Bool.true_and]

private theorem covered9 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations9
      (fifteenTripleWitnesses243_9 ++ fifteenFortyNineTripleWitnesses243_9) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_14 ++ fifteenFortyNineTripleWitnesses243_14) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_14, fifteen_forty_nine_triple_witnesses_checked_243_14, Bool.true_and]

private theorem covered14 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations14
      (fifteenTripleWitnesses243_14 ++ fifteenFortyNineTripleWitnesses243_14) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]))
      [] = true := by
  decide +kernel

private theorem combinedChecked15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_15 ++ fifteenFortyNineTripleWitnesses243_15) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_15, fifteen_forty_nine_triple_witnesses_checked_243_15, Bool.true_and]

private theorem covered15 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations15
      (fifteenTripleWitnesses243_15 ++ fifteenFortyNineTripleWitnesses243_15) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]))
      [] = true := by
  decide +kernel

private theorem combinedChecked16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_16 ++ fifteenFortyNineTripleWitnesses243_16) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_16, fifteen_forty_nine_triple_witnesses_checked_243_16, Bool.true_and]

private theorem covered16 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations16
      (fifteenTripleWitnesses243_16 ++ fifteenFortyNineTripleWitnesses243_16) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_18 ++ fifteenFortyNineTripleWitnesses243_18) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_18, fifteen_forty_nine_triple_witnesses_checked_243_18, Bool.true_and]

private theorem covered18 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations18
      (fifteenTripleWitnesses243_18 ++ fifteenFortyNineTripleWitnesses243_18) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]))
      [(0, 1), (0, 0), (0, 0), (0, 1), (0, 0), (0, 1)] = true := by
  decide +kernel

private theorem combinedChecked19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_19 ++ fifteenFortyNineTripleWitnesses243_19) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_19, fifteen_forty_nine_triple_witnesses_checked_243_19, Bool.true_and]

private theorem covered19 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations19
      (fifteenTripleWitnesses243_19 ++ fifteenFortyNineTripleWitnesses243_19) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_20 ++ fifteenFortyNineTripleWitnesses243_20) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_20, fifteen_forty_nine_triple_witnesses_checked_243_20, Bool.true_and]

private theorem covered20 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations20
      (fifteenTripleWitnesses243_20 ++ fifteenFortyNineTripleWitnesses243_20) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]))
      [(0, 1), (2, 1), (4, 1), (6, 1), (8, 1), (10, 1)] = true := by
  decide +kernel

private theorem combinedChecked21 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_21 ++ fifteenFortyNineTripleWitnesses243_21) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_21, fifteen_forty_nine_triple_witnesses_checked_243_21, Bool.true_and]

private theorem covered21 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations21
      (fifteenTripleWitnesses243_21 ++ fifteenFortyNineTripleWitnesses243_21) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_23 ++ fifteenFortyNineTripleWitnesses243_23) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_23, fifteen_forty_nine_triple_witnesses_checked_243_23, Bool.true_and]

private theorem covered23 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations23
      (fifteenTripleWitnesses243_23 ++ fifteenFortyNineTripleWitnesses243_23) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]))
      [(0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 0), (0, 0)] = true := by
  decide +kernel

private theorem combinedChecked24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_24 ++ fifteenFortyNineTripleWitnesses243_24) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_24, fifteen_forty_nine_triple_witnesses_checked_243_24, Bool.true_and]

private theorem covered24 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations24
      (fifteenTripleWitnesses243_24 ++ fifteenFortyNineTripleWitnesses243_24) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]))
      [(0, 0), (0, 0), (0, 0), (4, 0), (6, 0), (2, 0), (2, 0), (2, 0), (4, 0), (6, 0), (4, 0), (6, 0), (4, 0), (6, 0), (4, 0), (6, 0), (0, 0), (0, 0), (2, 0), (2, 0)] = true := by
  decide +kernel

private theorem combinedChecked25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_25 ++ fifteenFortyNineTripleWitnesses243_25) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_25, fifteen_forty_nine_triple_witnesses_checked_243_25, Bool.true_and]

private theorem covered25 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations25
      (fifteenTripleWitnesses243_25 ++ fifteenFortyNineTripleWitnesses243_25) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]))
      [(0, 0), (4, 0), (8, 0), (0, 0), (0, 0), (4, 0), (4, 0), (8, 0), (8, 0)] = true := by
  decide +kernel

private theorem combinedChecked28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_28 ++ fifteenFortyNineTripleWitnesses243_28) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_28, fifteen_forty_nine_triple_witnesses_checked_243_28, Bool.true_and]

private theorem covered28 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations28
      (fifteenTripleWitnesses243_28 ++ fifteenFortyNineTripleWitnesses243_28) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]))
      [(1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] = true := by
  decide +kernel

private theorem combinedChecked31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_31 ++ fifteenFortyNineTripleWitnesses243_31) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_31, fifteen_forty_nine_triple_witnesses_checked_243_31, Bool.true_and]

private theorem covered31 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations31
      (fifteenTripleWitnesses243_31 ++ fifteenFortyNineTripleWitnesses243_31) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]))
      [(0, 0), (0, 5), (1, 0), (0, 2), (1, 0), (1, 0), (0, 0), (1, 2), (0, 2), (0, 0), (2, 2), (1, 0), (1, 0), (1, 2), (1, 0), (0, 0), (3, 2), (0, 2), (0, 0), (2, 2), (0, 0)] = true := by
  decide +kernel

private theorem combinedChecked32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_32 ++ fifteenFortyNineTripleWitnesses243_32) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_32, fifteen_forty_nine_triple_witnesses_checked_243_32, Bool.true_and]

private theorem covered32 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations32
      (fifteenTripleWitnesses243_32 ++ fifteenFortyNineTripleWitnesses243_32) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]))
      [(0, 0), (0, 0), (0, 0), (0, 1), (2, 1), (1, 1), (3, 1), (0, 2), (0, 3), (2, 3), (2, 2)] = true := by
  decide +kernel

private theorem combinedChecked33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon243 residualRootTouching243 residualRootWidthOptions243
      (fifteenTripleWitnesses243_33 ++ fifteenFortyNineTripleWitnesses243_33) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_243_33, fifteen_forty_nine_triple_witnesses_checked_243_33, Bool.true_and]

private theorem covered33 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations33
      (fifteenTripleWitnesses243_33 ++ fifteenFortyNineTripleWitnesses243_33) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]))
      [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4)] = true := by
  decide +kernel

theorem residual_fifteen_forty_nine_triple_cuts_243 (iN : Fin 38) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 49) masks)
    (hCols : ResidualRootTripleColumns 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 6).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFifteenFortyNineTripleWidths (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations9_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered9 hWidth) combinedChecked9
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations14_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered14 hWidth) combinedChecked14
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations15_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered15 hWidth) combinedChecked15
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations16_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered16 hWidth) combinedChecked16
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations18_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered18 hWidth) combinedChecked18
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations19_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered19 hWidth) combinedChecked19
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations20_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered20 hWidth) combinedChecked20
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations21_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered21 hWidth) combinedChecked21
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations23_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered23 hWidth) combinedChecked23
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations24_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered24 hWidth) combinedChecked24
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations25_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered25 hWidth) combinedChecked25
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations28_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered28 hWidth) combinedChecked28
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations31_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered31 hWidth) combinedChecked31
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations32_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered32 hWidth) combinedChecked32
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_243 residual_root_width_options_243 _ _
      fifteen_forty_nine_permutations33_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered33 hWidth) combinedChecked33

end Erdos151.Order67
