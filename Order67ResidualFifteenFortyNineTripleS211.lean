import Order67ResidualFifteenFortyNineTripleModel
import Order67ResidualFifteenFortyNinePermutations0
import Order67ResidualFifteenFortyNinePermutations5
import Order67ResidualFifteenFortyNinePermutations10
import Order67ResidualFifteenFortyNineTripleS211Part1
import Order67ResidualFifteenFortyNineTripleS211Part2
import Order67ResidualFifteenFortyNineTripleS211Part3
import Order67ResidualFifteenFortyNineTripleS211Part4
import Order67ResidualFifteenFortyNineTripleS211Part5
import Order67ResidualFifteenFortyNineTripleS211Part6
import Order67ResidualFifteenFortyNineTripleS211Part7
import Order67ResidualFifteenFortyNineTripleS211Part8
import Order67ResidualFifteenFortyNineTripleS211Part9

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem combinedChecked9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_9 ++ fifteenFortyNineTripleWitnesses211_9) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_9, fifteen_forty_nine_triple_witnesses_checked_211_9, Bool.true_and]

private theorem covered9 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations9
      (fifteenTripleWitnesses211_9 ++ fifteenFortyNineTripleWitnesses211_9) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]))
      [(0, 1), (1, 1), (3, 1), (5, 1), (7, 1), (0, 2)] = true := by
  decide +kernel

private theorem combinedChecked14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_14 ++ fifteenFortyNineTripleWitnesses211_14) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_14, fifteen_forty_nine_triple_witnesses_checked_211_14, Bool.true_and]

private theorem covered14 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations14
      (fifteenTripleWitnesses211_14 ++ fifteenFortyNineTripleWitnesses211_14) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]))
      [] = true := by
  decide +kernel

private theorem combinedChecked15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_15 ++ fifteenFortyNineTripleWitnesses211_15) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_15, fifteen_forty_nine_triple_witnesses_checked_211_15, Bool.true_and]

private theorem covered15 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations15
      (fifteenTripleWitnesses211_15 ++ fifteenFortyNineTripleWitnesses211_15) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_16 ++ fifteenFortyNineTripleWitnesses211_16) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_16, fifteen_forty_nine_triple_witnesses_checked_211_16, Bool.true_and]

private theorem covered16 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations16
      (fifteenTripleWitnesses211_16 ++ fifteenFortyNineTripleWitnesses211_16) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]))
      [(0, 1), (2, 1), (4, 1), (6, 1), (0, 2), (8, 2)] = true := by
  decide +kernel

private theorem combinedChecked18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_18 ++ fifteenFortyNineTripleWitnesses211_18) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_18, fifteen_forty_nine_triple_witnesses_checked_211_18, Bool.true_and]

private theorem covered18 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations18
      (fifteenTripleWitnesses211_18 ++ fifteenFortyNineTripleWitnesses211_18) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]))
      [(0, 6), (0, 7), (0, 8), (1, 7), (0, 9), (1, 8), (0, 6), (0, 7), (1, 7), (0, 6), (0, 10), (0, 11), (1, 11), (0, 12), (0, 13), (0, 6), (0, 5), (0, 5), (0, 6), (0, 5), (0, 6)] = true := by
  decide +kernel

private theorem combinedChecked19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_19 ++ fifteenFortyNineTripleWitnesses211_19) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_19, fifteen_forty_nine_triple_witnesses_checked_211_19, Bool.true_and]

private theorem covered19 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations19
      (fifteenTripleWitnesses211_19 ++ fifteenFortyNineTripleWitnesses211_19) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]))
      [(0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)] = true := by
  decide +kernel

private theorem combinedChecked20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_20 ++ fifteenFortyNineTripleWitnesses211_20) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_20, fifteen_forty_nine_triple_witnesses_checked_211_20, Bool.true_and]

private theorem covered20 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations20
      (fifteenTripleWitnesses211_20 ++ fifteenFortyNineTripleWitnesses211_20) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]))
      [(2, 1), (0, 4), (0, 1), (1, 4), (0, 1), (0, 1), (2, 1), (3, 4), (0, 5), (2, 1), (2, 1), (1, 5), (5, 4), (2, 1), (2, 1), (3, 5), (0, 1), (0, 1), (7, 4), (9, 4), (0, 1)] = true := by
  decide +kernel

private theorem combinedChecked21 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_21 ++ fifteenFortyNineTripleWitnesses211_21) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_21, fifteen_forty_nine_triple_witnesses_checked_211_21, Bool.true_and]

private theorem covered21 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations21
      (fifteenTripleWitnesses211_21 ++ fifteenFortyNineTripleWitnesses211_21) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]))
      [(0, 0), (0, 1), (1, 1), (0, 2), (1, 0), (0, 0)] = true := by
  decide +kernel

private theorem combinedChecked23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_23 ++ fifteenFortyNineTripleWitnesses211_23) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_23, fifteen_forty_nine_triple_witnesses_checked_211_23, Bool.true_and]

private theorem covered23 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations23
      (fifteenTripleWitnesses211_23 ++ fifteenFortyNineTripleWitnesses211_23) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]))
      [(0, 0), (0, 0), (0, 8), (0, 8), (0, 8), (0, 7), (1, 7), (0, 9), (0, 9), (0, 9), (0, 7), (1, 7), (0, 7), (1, 7), (2, 9), (2, 9), (2, 9), (0, 7), (1, 7), (0, 7), (1, 7), (0, 7), (1, 7), (0, 0), (0, 0), (0, 0), (0, 8), (0, 8), (0, 9), (0, 9), (2, 9), (2, 9), (0, 0), (0, 0)] = true := by
  decide +kernel

private theorem combinedChecked24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_24 ++ fifteenFortyNineTripleWitnesses211_24) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_24, fifteen_forty_nine_triple_witnesses_checked_211_24, Bool.true_and]

private theorem covered24 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations24
      (fifteenTripleWitnesses211_24 ++ fifteenFortyNineTripleWitnesses211_24) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]))
      [(0, 0), (0, 0), (0, 5), (4, 4), (1, 5), (2, 0), (2, 0), (0, 4), (0, 4), (0, 4), (4, 0), (6, 0), (2, 5), (4, 4), (3, 5), (4, 0), (6, 0), (0, 6), (4, 4), (1, 6), (4, 0), (6, 0), (2, 6), (4, 4), (3, 6), (4, 0), (6, 0), (4, 0), (6, 0), (4, 0), (6, 0), (4, 0), (6, 0), (0, 0), (0, 0), (0, 0), (4, 6), (6, 6), (2, 0), (2, 0), (2, 0), (0, 4), (0, 4), (5, 6), (7, 6), (0, 7), (1, 7), (2, 7), (3, 7), (0, 0), (0, 0), (2, 0), (2, 0)] = true := by
  decide +kernel

private theorem combinedChecked25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_25 ++ fifteenFortyNineTripleWitnesses211_25) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_25, fifteen_forty_nine_triple_witnesses_checked_211_25, Bool.true_and]

private theorem covered25 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations25
      (fifteenTripleWitnesses211_25 ++ fifteenFortyNineTripleWitnesses211_25) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]))
      [(0, 0), (0, 0), (12, 0), (12, 0), (4, 0), (4, 0), (12, 0), (8, 0), (8, 0), (12, 0), (12, 0), (12, 0), (12, 0), (0, 0), (0, 0), (0, 0), (16, 0), (20, 0), (16, 0), (20, 0), (4, 0), (4, 0), (4, 0), (16, 0), (20, 0), (8, 0), (8, 0), (8, 0), (16, 0), (20, 0), (16, 0), (20, 0), (16, 0), (20, 0), (16, 0), (20, 0), (0, 0), (0, 0), (4, 0), (4, 0), (8, 0), (8, 0)] = true := by
  decide +kernel

private theorem combinedChecked28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_28 ++ fifteenFortyNineTripleWitnesses211_28) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_28, fifteen_forty_nine_triple_witnesses_checked_211_28, Bool.true_and]

private theorem covered28 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations28
      (fifteenTripleWitnesses211_28 ++ fifteenFortyNineTripleWitnesses211_28) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]))
      [(0, 0), (0, 4), (1, 0), (1, 4), (1, 0), (1, 0), (0, 0), (0, 4), (0, 5), (0, 0), (0, 2), (1, 0), (1, 0), (0, 2), (1, 0), (0, 0), (1, 2), (1, 2), (0, 0), (0, 2), (0, 0)] = true := by
  decide +kernel

private theorem combinedChecked31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_31 ++ fifteenFortyNineTripleWitnesses211_31) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_31, fifteen_forty_nine_triple_witnesses_checked_211_31, Bool.true_and]

private theorem covered31 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations31
      (fifteenTripleWitnesses211_31 ++ fifteenFortyNineTripleWitnesses211_31) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]))
      [(0, 1), (1, 1), (2, 14), (1, 1), (1, 0), (1, 1), (1, 0), (0, 0), (0, 1), (3, 14), (2, 14), (3, 14), (0, 4), (0, 0), (0, 1), (1, 4), (0, 14), (1, 1), (1, 0), (1, 1), (1, 0), (1, 0), (0, 14), (3, 14), (3, 14), (1, 4), (1, 1), (1, 0), (1, 0), (2, 4), (0, 0), (0, 1), (1, 14), (2, 14), (1, 14), (0, 4), (0, 0), (0, 1), (2, 14), (0, 0), (0, 14), (1, 14), (1, 14), (0, 14), (2, 4), (0, 0), (0, 1), (3, 4), (0, 0), (3, 4)] = true := by
  decide +kernel

private theorem combinedChecked32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_32 ++ fifteenFortyNineTripleWitnesses211_32) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_32, fifteen_forty_nine_triple_witnesses_checked_211_32, Bool.true_and]

private theorem covered32 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations32
      (fifteenTripleWitnesses211_32 ++ fifteenFortyNineTripleWitnesses211_32) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]))
      [(0, 0), (0, 0), (0, 10), (0, 11), (2, 10), (0, 12), (2, 12), (1, 10), (1, 11), (3, 10), (0, 13), (2, 13), (1, 12), (3, 12), (2, 9), (2, 9), (2, 9), (0, 14), (0, 15), (1, 14), (1, 15), (2, 9), (2, 9), (0, 9), (0, 9), (0, 9), (2, 15), (2, 14), (3, 15), (3, 14), (0, 16), (2, 16), (0, 9), (0, 9)] = true := by
  decide +kernel

private theorem combinedChecked33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon211 residualRootTouching211 residualRootWidthOptions211
      (fifteenTripleWitnesses211_33 ++ fifteenFortyNineTripleWitnesses211_33) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_211_33, fifteen_forty_nine_triple_witnesses_checked_211_33, Bool.true_and]

private theorem covered33 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations33
      (fifteenTripleWitnesses211_33 ++ fifteenFortyNineTripleWitnesses211_33) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]))
      [(0, 6), (0, 7), (0, 8), (1, 7), (0, 9), (1, 8), (1, 6), (0, 11), (1, 7), (1, 6), (0, 6), (0, 7), (1, 11), (0, 10), (0, 6), (0, 12), (0, 13), (1, 13), (0, 14), (1, 14), (0, 15)] = true := by
  decide +kernel

theorem residual_fifteen_forty_nine_triple_cuts_211 (iN : Fin 38) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 49) masks)
    (hCols : ResidualRootTripleColumns 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 6).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFifteenFortyNineTripleWidths (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations9_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered9 hWidth) combinedChecked9
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations14_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered14 hWidth) combinedChecked14
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations15_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered15 hWidth) combinedChecked15
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations16_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered16 hWidth) combinedChecked16
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations18_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered18 hWidth) combinedChecked18
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations19_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered19 hWidth) combinedChecked19
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations20_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered20 hWidth) combinedChecked20
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations21_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered21 hWidth) combinedChecked21
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations23_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered23 hWidth) combinedChecked23
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations24_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered24 hWidth) combinedChecked24
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations25_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered25 hWidth) combinedChecked25
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations28_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered28 hWidth) combinedChecked28
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations31_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered31 hWidth) combinedChecked31
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations32_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered32 hWidth) combinedChecked32
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_211 residual_root_width_options_211 _ _
      fifteen_forty_nine_permutations33_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered33 hWidth) combinedChecked33

end Erdos151.Order67
