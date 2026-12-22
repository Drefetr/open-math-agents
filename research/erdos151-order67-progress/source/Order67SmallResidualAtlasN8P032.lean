import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat32_0 : Array Nat := #[2105, 2353, 2217, 4460323679494111557789740, 2137, 2385, 2249, 4463865377135363135440988, 2105, 2353, 2217, 4466226560236060516878428, 2697, 3345, 2697, 5114787098294847860146228, 2105, 2353, 250, 250, 2137, 2385, 250, 250, 2105, 2353, 250, 250, 3345, 3345, 250, 67]
private theorem r32_0 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat32_0 (by decide +kernel)
private def dat32_32 : Array Nat := #[2105, 378, 2217, 378, 2137, 378, 2249, 378, 2105, 378, 2217, 378, 2697, 378, 2697, 67, 2105, 378, 250, 250, 2137, 378, 250, 67, 2105, 378, 250, 67, 2730, 67, 67, 67]
private theorem r32_32 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat32_32 (by decide +kernel)
private def dat32_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r32_64 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat32_64 (by decide +kernel)
private def dat32_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r32_96 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat32_96 (by decide +kernel)
private def dat32_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r32_128 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat32_128 (by decide +kernel)
private def dat32_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r32_160 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat32_160 (by decide +kernel)
private def dat32_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r32_192 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat32_192 (by decide +kernel)
private def dat32_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r32_224 : insertionInterval 8 (reps8[32]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat32_224 (by decide +kernel)
private theorem p32 : familyInterval 8 reps8 reps9 32 33 := singleton_family (join_interval (join_interval (join_interval r32_0 r32_32) (join_interval r32_64 r32_96)) (join_interval (join_interval r32_128 r32_160) (join_interval r32_192 r32_224)))
theorem residual_extension_8_32 : familyInterval 8 reps8 reps9 32 33 := p32
#print axioms residual_extension_8_32
end Erdos151.Order67.ResidualAtlas
