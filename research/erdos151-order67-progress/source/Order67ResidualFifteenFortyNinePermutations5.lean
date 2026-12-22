import Order67ResidualRootOrbit
import Order67TriangleFreeAtlasEightLevel6

/-! Checked relabelings of the six root neighbors. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNinePermutations19 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4]]

theorem fifteen_forty_nine_permutations19_checked :
    fifteenFortyNinePermutations19.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[19]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations20 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 4, 3, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 3, 0, 5, 2, 4],
    ResidualRootOrbit.permutationOfArray #[2, 0, 4, 1, 5, 3],
    ResidualRootOrbit.permutationOfArray #[2, 4, 0, 5, 1, 3],
    ResidualRootOrbit.permutationOfArray #[3, 1, 5, 0, 4, 2],
    ResidualRootOrbit.permutationOfArray #[3, 5, 1, 4, 0, 2],
    ResidualRootOrbit.permutationOfArray #[4, 2, 5, 0, 3, 1],
    ResidualRootOrbit.permutationOfArray #[4, 5, 2, 3, 0, 1],
    ResidualRootOrbit.permutationOfArray #[5, 3, 4, 1, 2, 0],
    ResidualRootOrbit.permutationOfArray #[5, 4, 3, 2, 1, 0]]

theorem fifteen_forty_nine_permutations20_checked :
    fifteenFortyNinePermutations20.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[20]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations21 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 4, 3, 5]]

theorem fifteen_forty_nine_permutations21_checked :
    fifteenFortyNinePermutations21.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[21]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations23 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 3, 5, 4]]

theorem fifteen_forty_nine_permutations23_checked :
    fifteenFortyNinePermutations23.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[23]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations24 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 3, 2]]

theorem fifteen_forty_nine_permutations24_checked :
    fifteenFortyNinePermutations24.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[24]?.getD #[])) = true := by
  decide +kernel

end Erdos151.Order67
