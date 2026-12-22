import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat100_0 : Array Nat := #[2105, 3153, 2217, 2465, 2137, 3153, 2249, 3719615319540233557119156, 2105, 2465, 2217, 2465, 2585, 3666, 2730, 2978, 2105, 3153, 250, 250, 2137, 3153, 250, 250, 2105, 2548648570979681435129964, 250, 250, 2585, 3666, 250, 67]
private theorem r100_0 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat100_0 (by decide +kernel)
private def dat100_32 : Array Nat := #[2105, 3153, 2217, 2170, 2137, 3153, 2249, 826, 2105, 2170, 2217, 378, 2585, 2618, 2618, 67, 2105, 3153, 250, 250, 2137, 3153, 250, 67, 2105, 2170, 250, 67, 2585, 67, 67, 67]
private theorem r100_32 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat100_32 (by decide +kernel)
private def dat100_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r100_64 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat100_64 (by decide +kernel)
private def dat100_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r100_96 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat100_96 (by decide +kernel)
private def dat100_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r100_128 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat100_128 (by decide +kernel)
private def dat100_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r100_160 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat100_160 (by decide +kernel)
private def dat100_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r100_192 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat100_192 (by decide +kernel)
private def dat100_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r100_224 : insertionInterval 8 (reps8[100]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat100_224 (by decide +kernel)
private theorem p100 : familyInterval 8 reps8 reps9 100 101 := singleton_family (join_interval (join_interval (join_interval r100_0 r100_32) (join_interval r100_64 r100_96)) (join_interval (join_interval r100_128 r100_160) (join_interval r100_192 r100_224)))
theorem residual_extension_8_100 : familyInterval 8 reps8 reps9 100 101 := p100
#print axioms residual_extension_8_100
end Erdos151.Order67.ResidualAtlas
