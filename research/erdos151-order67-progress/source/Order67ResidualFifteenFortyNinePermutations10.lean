import Order67ResidualRootOrbit
import Order67TriangleFreeAtlasEightLevel6

/-! Checked relabelings of the six root neighbors. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev fifteenFortyNinePermutations25 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 2, 3, 1, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 3, 1, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 3, 1, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 3, 1, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[0, 3, 2, 1, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 3, 2, 1, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 4, 5, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 0, 5, 4, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 4, 0, 5, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 4, 0, 5, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 4, 5, 0, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 4, 5, 0, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 5, 0, 4, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 5, 0, 4, 3, 2],
    ResidualRootOrbit.permutationOfArray #[1, 5, 4, 0, 2, 3],
    ResidualRootOrbit.permutationOfArray #[1, 5, 4, 0, 3, 2],
    ResidualRootOrbit.permutationOfArray #[2, 0, 4, 5, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 0, 4, 5, 3, 1],
    ResidualRootOrbit.permutationOfArray #[2, 0, 5, 4, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 0, 5, 4, 3, 1],
    ResidualRootOrbit.permutationOfArray #[2, 4, 0, 5, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 4, 0, 5, 3, 1],
    ResidualRootOrbit.permutationOfArray #[2, 4, 5, 0, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 4, 5, 0, 3, 1],
    ResidualRootOrbit.permutationOfArray #[2, 5, 0, 4, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 5, 0, 4, 3, 1],
    ResidualRootOrbit.permutationOfArray #[2, 5, 4, 0, 1, 3],
    ResidualRootOrbit.permutationOfArray #[2, 5, 4, 0, 3, 1],
    ResidualRootOrbit.permutationOfArray #[3, 0, 4, 5, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 0, 4, 5, 2, 1],
    ResidualRootOrbit.permutationOfArray #[3, 0, 5, 4, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 0, 5, 4, 2, 1],
    ResidualRootOrbit.permutationOfArray #[3, 4, 0, 5, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 4, 0, 5, 2, 1],
    ResidualRootOrbit.permutationOfArray #[3, 4, 5, 0, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 4, 5, 0, 2, 1],
    ResidualRootOrbit.permutationOfArray #[3, 5, 0, 4, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 5, 0, 4, 2, 1],
    ResidualRootOrbit.permutationOfArray #[3, 5, 4, 0, 1, 2],
    ResidualRootOrbit.permutationOfArray #[3, 5, 4, 0, 2, 1],
    ResidualRootOrbit.permutationOfArray #[4, 1, 2, 3, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 1, 2, 3, 5, 0],
    ResidualRootOrbit.permutationOfArray #[4, 1, 3, 2, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 1, 3, 2, 5, 0],
    ResidualRootOrbit.permutationOfArray #[4, 2, 1, 3, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 2, 1, 3, 5, 0],
    ResidualRootOrbit.permutationOfArray #[4, 2, 3, 1, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 2, 3, 1, 5, 0],
    ResidualRootOrbit.permutationOfArray #[4, 3, 1, 2, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 3, 1, 2, 5, 0],
    ResidualRootOrbit.permutationOfArray #[4, 3, 2, 1, 0, 5],
    ResidualRootOrbit.permutationOfArray #[4, 3, 2, 1, 5, 0],
    ResidualRootOrbit.permutationOfArray #[5, 1, 2, 3, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 1, 2, 3, 4, 0],
    ResidualRootOrbit.permutationOfArray #[5, 1, 3, 2, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 1, 3, 2, 4, 0],
    ResidualRootOrbit.permutationOfArray #[5, 2, 1, 3, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 2, 1, 3, 4, 0],
    ResidualRootOrbit.permutationOfArray #[5, 2, 3, 1, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 2, 3, 1, 4, 0],
    ResidualRootOrbit.permutationOfArray #[5, 3, 1, 2, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 3, 1, 2, 4, 0],
    ResidualRootOrbit.permutationOfArray #[5, 3, 2, 1, 0, 4],
    ResidualRootOrbit.permutationOfArray #[5, 3, 2, 1, 4, 0]]

theorem fifteen_forty_nine_permutations25_checked :
    fifteenFortyNinePermutations25.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[25]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations28 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4]]

theorem fifteen_forty_nine_permutations28_checked :
    fifteenFortyNinePermutations28.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[28]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations31 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4],
    ResidualRootOrbit.permutationOfArray #[2, 3, 0, 1, 4, 5],
    ResidualRootOrbit.permutationOfArray #[3, 2, 1, 0, 5, 4]]

theorem fifteen_forty_nine_permutations31_checked :
    fifteenFortyNinePermutations31.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[31]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations32 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 1, 3, 2, 4, 5],
    ResidualRootOrbit.permutationOfArray #[1, 0, 2, 3, 5, 4],
    ResidualRootOrbit.permutationOfArray #[1, 0, 3, 2, 5, 4]]

theorem fifteen_forty_nine_permutations32_checked :
    fifteenFortyNinePermutations32.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[32]?.getD #[])) = true := by
  decide +kernel

abbrev fifteenFortyNinePermutations33 : List (Fin 6 → Fin 6) := [ResidualRootOrbit.permutationOfArray #[0, 1, 2, 3, 4, 5],
    ResidualRootOrbit.permutationOfArray #[0, 2, 1, 4, 3, 5]]

theorem fifteen_forty_nine_permutations33_checked :
    fifteenFortyNinePermutations33.all
      (ResidualRootOrbit.permCheck (atlasLevel6Rows[33]?.getD #[])) = true := by
  decide +kernel

end Erdos151.Order67
