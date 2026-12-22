import Order67ResidualRootOrbit
import Order67TriangleFreeAtlasEightLevel6

/-! Checked relabelings of the six root neighbors. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNinePermutations9 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 4, 3, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 4, 1, 5, 3],
    ResidualRootOrbit.permutationOfArray #[0, 3, 1, 5, 2, 4],
    ResidualRootOrbit.permutationOfArray #[0, 3, 5, 1, 4, 2],
    ResidualRootOrbit.permutationOfArray #[0, 4, 2, 5, 1, 3],
    ResidualRootOrbit.permutationOfArray #[0, 4, 5, 2, 3, 1],
    ResidualRootOrbit.permutationOfArray #[0, 5, 3, 4, 1, 2],
    ResidualRootOrbit.permutationOfArray #[0, 5, 4, 3, 2, 1]]

theorem fifteen_forty_nine_permutations9_checked :
    fifteenFortyNinePermutations9.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[9]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations14 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[0, 1, 4, 5, 3, 2],
    ResidualRootOrbit.permutationOfArray #[0, 1, 5, 4, 2, 3],
    ResidualRootOrbit.permutationOfArray #[0, 1, 5, 4, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 3, 2],
    ResidualRootOrbit.permutationOfArray #[2, 3, 0, 1, 4, 5],
    ResidualRootOrbit.permutationOfArray #[2, 3, 0, 1, 5, 4],
    ResidualRootOrbit.permutationOfArray #[2, 3, 1, 0, 4, 5],
    ResidualRootOrbit.permutationOfArray #[2, 3, 1, 0, 5, 4],
    ResidualRootOrbit.permutationOfArray #[2, 3, 4, 5, 0, 1],
    ResidualRootOrbit.permutationOfArray #[2, 3, 4, 5, 1, 0],
    ResidualRootOrbit.permutationOfArray #[2, 3, 5, 4, 0, 1],
    ResidualRootOrbit.permutationOfArray #[2, 3, 5, 4, 1, 0],
    ResidualRootOrbit.permutationOfArray #[3, 2, 0, 1, 4, 5],
    ResidualRootOrbit.permutationOfArray #[3, 2, 0, 1, 5, 4],
    ResidualRootOrbit.permutationOfArray #[3, 2, 1, 0, 4, 5],
    ResidualRootOrbit.permutationOfArray #[3, 2, 1, 0, 5, 4],
    ResidualRootOrbit.permutationOfArray #[3, 2, 4, 5, 0, 1],
    ResidualRootOrbit.permutationOfArray #[3, 2, 4, 5, 1, 0],
    ResidualRootOrbit.permutationOfArray #[3, 2, 5, 4, 0, 1],
    ResidualRootOrbit.permutationOfArray #[3, 2, 5, 4, 1, 0],
    ResidualRootOrbit.permutationOfArray #[4, 5, 0, 1, 2, 3],
    ResidualRootOrbit.permutationOfArray #[4, 5, 0, 1, 3, 2],
    ResidualRootOrbit.permutationOfArray #[4, 5, 1, 0, 2, 3],
    ResidualRootOrbit.permutationOfArray #[4, 5, 1, 0, 3, 2],
    ResidualRootOrbit.permutationOfArray #[4, 5, 2, 3, 0, 1],
    ResidualRootOrbit.permutationOfArray #[4, 5, 2, 3, 1, 0],
    ResidualRootOrbit.permutationOfArray #[4, 5, 3, 2, 0, 1],
    ResidualRootOrbit.permutationOfArray #[4, 5, 3, 2, 1, 0],
    ResidualRootOrbit.permutationOfArray #[5, 4, 0, 1, 2, 3],
    ResidualRootOrbit.permutationOfArray #[5, 4, 0, 1, 3, 2],
    ResidualRootOrbit.permutationOfArray #[5, 4, 1, 0, 2, 3],
    ResidualRootOrbit.permutationOfArray #[5, 4, 1, 0, 3, 2],
    ResidualRootOrbit.permutationOfArray #[5, 4, 2, 3, 0, 1],
    ResidualRootOrbit.permutationOfArray #[5, 4, 2, 3, 1, 0],
    ResidualRootOrbit.permutationOfArray #[5, 4, 3, 2, 0, 1],
    ResidualRootOrbit.permutationOfArray #[5, 4, 3, 2, 1, 0]]

theorem fifteen_forty_nine_permutations14_checked :
    fifteenFortyNinePermutations14.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[14]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations15 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4]]

theorem fifteen_forty_nine_permutations15_checked :
    fifteenFortyNinePermutations15.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[15]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations16 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 4, 3, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 5, 2, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 4, 2, 5, 3],
    ResidualRootOrbit.permutationOfArray #[0, 1, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[0, 1, 5, 3, 4, 2],
    ResidualRootOrbit.permutationOfArray #[0, 1, 5, 4, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 4, 3, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 5, 2, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 2, 5, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 3, 4, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 3, 2]]

theorem fifteen_forty_nine_permutations16_checked :
    fifteenFortyNinePermutations16.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[16]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations18 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 4, 3, 5]]

theorem fifteen_forty_nine_permutations18_checked :
    fifteenFortyNinePermutations18.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[18]?.getD #[])) = true := by
  decide +kernel

end Erdos151.Order67
