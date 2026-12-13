import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat103_0 : Array Nat := #[2105, 3153, 2217, 2465, 2137, 3153, 2697, 3393, 2105, 2465, 2217, 2465, 2585, 3666, 2697, 4541462191144682557341772, 2105, 3153, 3393, 3393, 2137, 3153, 3393, 3393, 2105, 3186, 250, 250, 2585, 3666, 250, 67]
private theorem r103_0 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat103_0 (by decide +kernel)
private def dat103_32 : Array Nat := #[2105, 3153, 2217, 378, 2137, 3153, 2697, 378, 2105, 2618, 2217, 378, 2585, 2618, 2697, 67, 2105, 3153, 2170, 378, 2137, 3153, 698, 67, 2105, 2170, 250, 67, 2585, 67, 67, 67]
private theorem r103_32 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat103_32 (by decide +kernel)
private def dat103_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r103_64 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat103_64 (by decide +kernel)
private def dat103_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r103_96 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat103_96 (by decide +kernel)
private def dat103_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r103_128 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat103_128 (by decide +kernel)
private def dat103_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r103_160 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat103_160 (by decide +kernel)
private def dat103_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r103_192 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat103_192 (by decide +kernel)
private def dat103_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r103_224 : insertionInterval 8 (reps8[103]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat103_224 (by decide +kernel)
private theorem p103 : familyInterval 8 reps8 reps9 103 104 := singleton_family (join_interval (join_interval (join_interval r103_0 r103_32) (join_interval r103_64 r103_96)) (join_interval (join_interval r103_128 r103_160) (join_interval r103_192 r103_224)))
theorem residual_extension_8_103 : familyInterval 8 reps8 reps9 103 104 := p103
#print axioms residual_extension_8_103
end Erdos151.Order67.ResidualAtlas
