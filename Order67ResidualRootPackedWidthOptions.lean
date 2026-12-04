import Order67ResidualRootCut
import Order67TriangleFreeAtlasEightLevel8

/-! Precomputed width domains for the three nonneighbor atlas graphs. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev residualRootWidthOptions211 : Array (List Nat) :=
  #[[0], [1, 2, 4, 8, 16, 32, 64, 128], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192], [7, 11, 13, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 52, 56, 69, 70, 73, 76, 82, 84, 97, 98, 100, 104, 112, 133, 137, 138, 140, 145, 146, 148, 152, 162, 168, 176, 193, 194, 196, 200, 208, 224], [23, 27, 29, 39, 43, 45, 54, 58, 60, 77, 86, 101, 102, 105, 108, 114, 116, 141, 149, 153, 154, 156, 170, 178, 184, 197, 201, 204, 210, 212, 226, 232, 240], [109, 118, 157, 186, 205, 242], [], [], []]

theorem residual_root_width_options_211 :
    ResidualRootWidthOptionsValid 8 (atlasLevel8Rows[211]?.getD #[]) residualRootWidthOptions211 := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

abbrev residualRootWidthOptions215 : Array (List Nat) :=
  #[[0], [1, 2, 4, 8, 16, 32, 64, 128], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192], [7, 11, 13, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 52, 56, 67, 69, 70, 73, 76, 82, 84, 97, 98, 100, 104, 112, 131, 133, 137, 138, 140, 145, 146, 148, 152, 162, 168, 176, 193, 194, 196, 200, 208, 224], [23, 27, 29, 39, 43, 45, 54, 58, 60, 71, 77, 86, 99, 101, 102, 105, 108, 114, 116, 139, 141, 147, 149, 153, 154, 156, 170, 178, 184, 195, 197, 201, 204, 210, 212, 226, 232, 240], [103, 109, 118, 155, 157, 186, 205, 242], [], [], []]

theorem residual_root_width_options_215 :
    ResidualRootWidthOptionsValid 8 (atlasLevel8Rows[215]?.getD #[]) residualRootWidthOptions215 := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

abbrev residualRootWidthOptions243 : Array (List Nat) :=
  #[[0], [1, 2, 4, 8, 16, 32, 64, 128], [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192], [7, 11, 13, 14, 19, 21, 25, 28, 35, 38, 42, 44, 49, 50, 67, 69, 70, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 196, 200, 208, 224], [15, 29, 46, 51, 71, 83, 85, 92, 99, 102, 108, 113, 114, 139, 147, 153, 156, 163, 170, 172, 177, 178, 204, 212, 216, 228, 232, 240], [115, 179, 220, 236], [], [], []]

theorem residual_root_width_options_243 :
    ResidualRootWidthOptionsValid 8 (atlasLevel8Rows[243]?.getD #[]) residualRootWidthOptions243 := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

end Erdos151.Order67
