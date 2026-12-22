import Order67ResidualFifteenFortyNineTripleModel
import Order67ResidualFifteenFortyNinePermutations0
import Order67ResidualFifteenFortyNinePermutations5
import Order67ResidualFifteenFortyNinePermutations10
import Order67ResidualFifteenFortyNineTripleS215Part1
import Order67ResidualFifteenFortyNineTripleS215Part2
import Order67ResidualFifteenFortyNineTripleS215Part3
import Order67ResidualFifteenFortyNineTripleS215Part4
import Order67ResidualFifteenFortyNineTripleS215Part5
import Order67ResidualFifteenFortyNineTripleS215Part6
import Order67ResidualFifteenFortyNineTripleS215Part7
import Order67ResidualFifteenFortyNineTripleS215Part8
import Order67ResidualFifteenFortyNineTripleS215Part9
import Order67ResidualFifteenFortyNineTripleS215Part10

/-! Coverage and exclusion for one nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem combinedChecked9 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[9]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_9 ++ fifteenFortyNineTripleWitnesses215_9) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_9, fifteen_forty_nine_triple_witnesses_checked_215_9, Bool.true_and]

private theorem covered9 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations9
      (fifteenTripleWitnesses215_9 ++ fifteenFortyNineTripleWitnesses215_9) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]))
      [(0, 6), (0, 7), (1, 6), (2, 7), (0, 8), (3, 6), (1, 8), (4, 7), (7, 8), (5, 6), (3, 8), (5, 8), (6, 7), (8, 7), (7, 6), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 9)] = true := by
  decide +kernel

private theorem combinedChecked14 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[14]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_14 ++ fifteenFortyNineTripleWitnesses215_14) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_14, fifteen_forty_nine_triple_witnesses_checked_215_14, Bool.true_and]

private theorem covered14 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations14
      (fifteenTripleWitnesses215_14 ++ fifteenFortyNineTripleWitnesses215_14) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]))
      [(0, 0)] = true := by
  decide +kernel

private theorem combinedChecked15 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[15]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_15 ++ fifteenFortyNineTripleWitnesses215_15) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_15, fifteen_forty_nine_triple_witnesses_checked_215_15, Bool.true_and]

private theorem covered15 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations15
      (fifteenTripleWitnesses215_15 ++ fifteenFortyNineTripleWitnesses215_15) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]))
      [(0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (2, 3)] = true := by
  decide +kernel

private theorem combinedChecked16 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[16]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_16 ++ fifteenFortyNineTripleWitnesses215_16) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_16, fifteen_forty_nine_triple_witnesses_checked_215_16, Bool.true_and]

private theorem covered16 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations16
      (fifteenTripleWitnesses215_16 ++ fifteenFortyNineTripleWitnesses215_16) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]))
      [(0, 0), (0, 4), (2, 0), (1, 4), (2, 0), (2, 0), (0, 0), (3, 4), (5, 4), (0, 0), (0, 2), (2, 2), (2, 2), (0, 2), (0, 5), (8, 2), (10, 2), (10, 2), (8, 2), (0, 6), (8, 5)] = true := by
  decide +kernel

private theorem combinedChecked18 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[18]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_18 ++ fifteenFortyNineTripleWitnesses215_18) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_18, fifteen_forty_nine_triple_witnesses_checked_215_18, Bool.true_and]

private theorem covered18 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations18
      (fifteenTripleWitnesses215_18 ++ fifteenFortyNineTripleWitnesses215_18) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]))
      [(0, 11), (0, 12), (1, 11), (0, 13), (0, 2), (1, 12), (0, 2), (0, 0), (0, 14), (0, 15), (1, 14), (0, 16), (1, 15), (0, 0), (0, 17), (1, 17), (0, 6), (0, 18), (0, 2), (1, 18), (0, 2), (0, 2), (0, 6), (0, 19), (1, 19), (0, 6), (0, 9), (0, 2), (0, 2), (0, 9), (0, 0), (0, 20), (0, 7), (1, 20), (0, 7), (0, 7), (0, 0), (0, 21), (1, 21), (0, 0), (0, 10), (0, 7), (0, 7), (0, 10), (0, 7), (0, 0), (0, 8), (0, 8), (0, 0), (0, 8)] = true := by
  decide +kernel

private theorem combinedChecked19 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[19]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_19 ++ fifteenFortyNineTripleWitnesses215_19) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_19, fifteen_forty_nine_triple_witnesses_checked_215_19, Bool.true_and]

private theorem covered19 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations19
      (fifteenTripleWitnesses215_19 ++ fifteenFortyNineTripleWitnesses215_19) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]))
      [(0, 6), (0, 7), (1, 6), (0, 8), (0, 9), (0, 10), (1, 9), (1, 8), (0, 11), (1, 10), (0, 4), (0, 12), (0, 13), (0, 14), (0, 15), (1, 12), (1, 4), (1, 14), (1, 13), (0, 16), (1, 15)] = true := by
  decide +kernel

private theorem combinedChecked20 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[20]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_20 ++ fifteenFortyNineTripleWitnesses215_20) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_20, fifteen_forty_nine_triple_witnesses_checked_215_20, Bool.true_and]

private theorem covered20 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations20
      (fifteenTripleWitnesses215_20 ++ fifteenFortyNineTripleWitnesses215_20) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]))
      [(0, 11), (2, 11), (1, 11), (0, 12), (2, 0), (4, 11), (2, 0), (0, 0), (2, 12), (3, 11), (0, 13), (2, 13), (0, 14), (0, 0), (6, 11), (2, 14), (0, 0), (1, 13), (1, 14), (4, 12), (4, 13), (5, 11), (0, 0), (7, 13), (9, 13), (0, 0), (0, 0), (4, 14), (8, 11), (0, 0), (3, 14), (3, 13), (2, 0), (5, 13), (2, 0), (2, 0), (6, 13), (6, 12), (11, 13), (7, 11), (8, 13), (10, 13), (8, 12), (10, 12), (9, 11), (6, 14), (2, 0), (2, 0), (10, 11), (11, 11)] = true := by
  decide +kernel

private theorem combinedChecked21 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[21]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_21 ++ fifteenFortyNineTripleWitnesses215_21) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_21, fifteen_forty_nine_triple_witnesses_checked_215_21, Bool.true_and]

private theorem covered21 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations21
      (fifteenTripleWitnesses215_21 ++ fifteenFortyNineTripleWitnesses215_21) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]))
      [(0, 6), (0, 7), (0, 8), (1, 7), (0, 9), (1, 8), (0, 10), (0, 11), (1, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (1, 13), (1, 15), (1, 14), (1, 16), (0, 18), (1, 17)] = true := by
  decide +kernel

private theorem combinedChecked23 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[23]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_23 ++ fifteenFortyNineTripleWitnesses215_23) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_23, fifteen_forty_nine_triple_witnesses_checked_215_23, Bool.true_and]

private theorem covered23 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations23
      (fifteenTripleWitnesses215_23 ++ fifteenFortyNineTripleWitnesses215_23) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]))
      [(0, 0), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 3), (0, 3), (0, 11), (0, 12), (1, 11), (0, 4), (1, 4), (0, 6), (0, 6), (0, 6), (0, 4), (1, 4), (2, 3), (2, 3), (2, 11), (2, 12), (3, 11), (0, 4), (1, 4), (0, 13), (0, 14), (1, 13), (0, 4), (1, 4), (0, 4), (1, 4), (2, 6), (2, 6), (2, 6), (0, 4), (1, 4), (0, 4), (1, 4), (0, 0), (0, 0), (0, 1), (0, 1), (0, 1), (0, 10), (1, 10), (0, 3), (0, 3), (0, 3), (0, 10), (1, 10), (0, 6), (0, 6), (2, 3), (2, 3), (2, 3), (0, 10), (1, 10), (0, 10), (1, 10), (2, 6), (2, 6), (0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (0, 3), (0, 3), (2, 3), (2, 3)] = true := by
  decide +kernel

private theorem combinedChecked24 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[24]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_24 ++ fifteenFortyNineTripleWitnesses215_24) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_24, fifteen_forty_nine_triple_witnesses_checked_215_24, Bool.true_and]

private theorem covered24 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations24
      (fifteenTripleWitnesses215_24 ++ fifteenFortyNineTripleWitnesses215_24) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]))
      [(0, 0), (4, 1), (4, 1), (2, 0), (0, 5), (0, 5), (0, 1), (4, 5), (1, 1), (5, 1), (5, 1), (0, 1), (4, 5), (1, 1), (4, 0), (6, 0), (0, 9), (0, 9), (0, 1), (4, 5), (1, 1), (2, 9), (2, 9), (0, 1), (4, 5), (1, 1), (4, 0), (6, 0), (0, 1), (4, 5), (1, 1), (4, 0), (6, 0), (0, 1), (4, 5), (1, 1), (4, 0), (6, 0), (0, 1), (4, 5), (1, 1), (4, 0), (6, 0), (4, 0), (6, 0), (0, 0), (0, 0), (4, 1), (4, 1), (4, 1), (2, 0), (2, 0), (0, 5), (0, 5), (0, 5), (4, 9), (6, 9), (5, 1), (5, 1), (5, 1), (4, 9), (6, 9), (0, 9), (0, 9), (0, 9), (4, 9), (6, 9), (2, 9), (2, 9), (2, 9), (4, 9), (6, 9), (4, 9), (6, 9), (4, 9), (6, 9), (4, 9), (6, 9), (0, 0), (0, 0), (0, 0), (4, 1), (4, 1), (2, 0), (2, 0), (2, 0), (0, 5), (0, 5), (5, 1), (5, 1), (0, 9), (0, 9), (2, 9), (2, 9)] = true := by
  decide +kernel

private theorem combinedChecked25 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[25]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_25 ++ fifteenFortyNineTripleWitnesses215_25) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_25, fifteen_forty_nine_triple_witnesses_checked_215_25, Bool.true_and]

private theorem covered25 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations25
      (fifteenTripleWitnesses215_25 ++ fifteenFortyNineTripleWitnesses215_25) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]))
      [(0, 0), (0, 1), (0, 1), (2, 1), (2, 1), (12, 0), (4, 0), (4, 1), (4, 1), (8, 0), (12, 1), (14, 1), (12, 0), (8, 1), (8, 1), (12, 0), (6, 1), (6, 1), (12, 0), (10, 1), (10, 1), (12, 0), (12, 0), (0, 0), (0, 0), (0, 1), (0, 1), (0, 1), (2, 1), (2, 1), (2, 1), (16, 0), (20, 0), (4, 0), (4, 0), (4, 1), (4, 1), (4, 1), (8, 0), (8, 0), (16, 1), (0, 6), (20, 1), (16, 0), (20, 0), (8, 1), (8, 1), (8, 1), (16, 0), (20, 0), (6, 1), (6, 1), (6, 1), (16, 0), (20, 0), (10, 1), (10, 1), (10, 1), (16, 0), (20, 0), (16, 0), (20, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (2, 1), (2, 1), (4, 0), (4, 0), (4, 0), (4, 1), (4, 1), (8, 0), (8, 0), (8, 0), (18, 1), (22, 1), (8, 1), (8, 1), (6, 1), (6, 1), (10, 1), (10, 1)] = true := by
  decide +kernel

private theorem combinedChecked28 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[28]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_28 ++ fifteenFortyNineTripleWitnesses215_28) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_28, fifteen_forty_nine_triple_witnesses_checked_215_28, Bool.true_and]

private theorem covered28 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations28
      (fifteenTripleWitnesses215_28 ++ fifteenFortyNineTripleWitnesses215_28) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]))
      [(0, 13), (1, 13), (0, 10), (0, 14), (1, 0), (0, 15), (1, 0), (0, 0), (1, 14), (1, 10), (0, 10), (1, 10), (1, 10), (0, 0), (1, 15), (0, 10), (0, 6), (1, 12), (1, 0), (1, 12), (1, 0), (1, 0), (0, 6), (0, 11), (0, 11), (0, 6), (0, 7), (1, 0), (1, 0), (0, 7), (0, 0), (0, 12), (1, 6), (1, 11), (1, 6), (1, 6), (0, 0), (0, 12), (1, 11), (0, 0), (0, 6), (1, 6), (1, 6), (0, 6), (1, 6), (0, 0), (1, 7), (1, 7), (0, 0), (0, 6)] = true := by
  decide +kernel

private theorem combinedChecked31 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[31]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_31 ++ fifteenFortyNineTripleWitnesses215_31) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_31, fifteen_forty_nine_triple_witnesses_checked_215_31, Bool.true_and]

private theorem covered31 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations31
      (fifteenTripleWitnesses215_31 ++ fifteenFortyNineTripleWitnesses215_31) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]))
      [(0, 12), (0, 13), (1, 0), (0, 4), (1, 0), (0, 3), (0, 0), (1, 13), (0, 2), (0, 14), (1, 2), (0, 4), (1, 2), (1, 3), (0, 0), (1, 4), (0, 2), (1, 4), (0, 4), (2, 13), (1, 0), (0, 15), (1, 0), (0, 3), (1, 0), (0, 3), (2, 2), (0, 16), (1, 2), (0, 17), (1, 2), (1, 2), (2, 2), (1, 4), (1, 4), (2, 4), (1, 0), (0, 3), (1, 0), (0, 3), (0, 3), (2, 4), (1, 2), (1, 2), (1, 4), (0, 0), (3, 13), (0, 2), (1, 16), (3, 2), (0, 4), (3, 2), (1, 3), (0, 0), (1, 15), (0, 2), (1, 17), (0, 4), (1, 3), (0, 0), (0, 2), (2, 2), (2, 14), (3, 2), (2, 17), (3, 2), (3, 2), (2, 2), (3, 17), (0, 18), (2, 2), (2, 4), (3, 2), (3, 2), (2, 4), (1, 3), (0, 0), (3, 4), (0, 2), (3, 4), (0, 4), (1, 3), (0, 0), (0, 2), (1, 3), (2, 2), (3, 4), (3, 4), (2, 2), (2, 4)] = true := by
  decide +kernel

private theorem combinedChecked32 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[32]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_32 ++ fifteenFortyNineTripleWitnesses215_32) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_32, fifteen_forty_nine_triple_witnesses_checked_215_32, Bool.true_and]

private theorem covered32 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations32
      (fifteenTripleWitnesses215_32 ++ fifteenFortyNineTripleWitnesses215_32) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]))
      [(0, 0), (0, 24), (2, 24), (0, 25), (0, 26), (2, 25), (1, 24), (3, 24), (0, 27), (0, 28), (2, 27), (0, 4), (2, 4), (1, 25), (1, 26), (3, 25), (1, 4), (3, 4), (0, 0), (0, 0), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (1, 29), (1, 30), (1, 31), (0, 34), (0, 35), (1, 32), (1, 33), (0, 0), (0, 0), (0, 0), (0, 36), (0, 37), (1, 36), (1, 37), (2, 0), (2, 0), (2, 31), (2, 30), (2, 29), (2, 33), (2, 32), (3, 31), (3, 30), (3, 29), (2, 35), (2, 34), (3, 33), (3, 32), (0, 22), (0, 22), (0, 22), (0, 38), (2, 38), (1, 38), (3, 38), (0, 23), (0, 23), (2, 0), (2, 0), (2, 0), (2, 37), (2, 36), (3, 37), (3, 36), (2, 23), (2, 23)] = true := by
  decide +kernel

private theorem combinedChecked33 :
    residualRootTripleWidthWitnessCheckWithOptions 8 6 (atlasLevel6Rows[33]?.getD #[])
      residualRootCommon215 residualRootTouching215 residualRootWidthOptions215
      (fifteenTripleWitnesses215_33 ++ fifteenFortyNineTripleWitnesses215_33) = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions_append,
    fifteen_triple_witnesses_checked_215_33, fifteen_forty_nine_triple_witnesses_checked_215_33, Bool.true_and]

private theorem covered33 :
    ResidualRootOrbit.widthRoutesCovered 6 fifteenFortyNinePermutations33
      (fifteenTripleWitnesses215_33 ++ fifteenFortyNineTripleWitnesses215_33) (residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]))
      [(0, 18), (0, 19), (1, 18), (0, 20), (0, 2), (1, 19), (0, 2), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0, 7), (1, 21), (1, 24), (1, 26), (1, 22), (1, 25), (1, 23), (0, 29), (0, 30), (1, 30), (0, 31), (1, 27), (1, 7), (1, 28), (1, 31), (0, 32), (0, 33), (0, 14), (1, 33), (0, 14), (0, 14), (0, 34), (0, 15), (0, 15), (0, 35), (1, 34), (1, 15), (1, 15), (0, 36), (1, 35), (0, 17), (0, 17), (0, 17), (0, 17), (0, 17)] = true := by
  decide +kernel

theorem residual_fifteen_forty_nine_triple_cuts_215 (iN : Fin 38) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 49) masks)
    (hCols : ResidualRootTripleColumns 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks)
    (hWidth : ((List.range 6).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualFifteenFortyNineTripleWidths (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model hCols hWidth
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations9_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered9 hWidth) combinedChecked9
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations14_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered14 hWidth) combinedChecked14
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations15_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered15 hWidth) combinedChecked15
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations16_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered16 hWidth) combinedChecked16
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations18_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered18 hWidth) combinedChecked18
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations19_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered19 hWidth) combinedChecked19
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations20_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered20 hWidth) combinedChecked20
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations21_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered21 hWidth) combinedChecked21
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations23_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered23 hWidth) combinedChecked23
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations24_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered24 hWidth) combinedChecked24
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations25_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered25 hWidth) combinedChecked25
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations28_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered28 hWidth) combinedChecked28
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations31_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered31 hWidth) combinedChecked31
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations32_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered32 hWidth) combinedChecked32
  · exact ResidualRootOrbit.covered_width_excluded_with_options model hCols
      residual_root_pair_tables_215 residual_root_width_options_215 _ _
      fifteen_forty_nine_permutations33_checked
      (ResidualRootOrbit.width_routes_covered_of_mem covered33 hWidth) combinedChecked33

end Erdos151.Order67
