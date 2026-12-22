import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat101_0 : Array Nat := #[2105, 2353, 2217, 2465, 2137, 3153, 2633, 4463847616768017886642364, 2105, 2353, 2217, 2465, 2697, 3345, 2697, 5114787098294847860146244, 2105, 2353, 2633, 3378, 2137, 3153, 2633, 5002040560375376870639764, 2105, 2353, 2730, 3378, 3345, 3345, 250, 67]
private theorem r101_0 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat101_0 (by decide +kernel)
private def dat101_32 : Array Nat := #[2105, 3153, 2217, 2730, 2137, 3153, 2633, 5042032527178012649619604, 2105, 2730, 2217, 2730, 2697, 378, 2697, 67, 2105, 3153, 2633, 442, 2137, 3153, 2633, 67, 2105, 2730, 2730, 67, 746, 67, 67, 67]
private theorem r101_32 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat101_32 (by decide +kernel)
private def dat101_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r101_64 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat101_64 (by decide +kernel)
private def dat101_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r101_96 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat101_96 (by decide +kernel)
private def dat101_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r101_128 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat101_128 (by decide +kernel)
private def dat101_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r101_160 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat101_160 (by decide +kernel)
private def dat101_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r101_192 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat101_192 (by decide +kernel)
private def dat101_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r101_224 : insertionInterval 8 (reps8[101]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat101_224 (by decide +kernel)
private theorem p101 : familyInterval 8 reps8 reps9 101 102 := singleton_family (join_interval (join_interval (join_interval r101_0 r101_32) (join_interval r101_64 r101_96)) (join_interval (join_interval r101_128 r101_160) (join_interval r101_192 r101_224)))
theorem residual_extension_8_101 : familyInterval 8 reps8 reps9 101 102 := p101
#print axioms residual_extension_8_101
end Erdos151.Order67.ResidualAtlas
