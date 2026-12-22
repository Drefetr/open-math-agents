import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat75_0 : Array Nat := #[2105, 2385, 2217, 2881, 2137, 2385, 2881, 2881, 2105, 2945, 2217, 2945, 2945, 2945, 2945, 2945, 2105, 2385, 3113, 2881, 2137, 2385, 2881, 2881, 2105, 2690276128239116310552756, 3113, 4965756467664042829971628, 250, 250, 250, 67]
private theorem r75_0 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat75_0 (by decide +kernel)
private def dat75_32 : Array Nat := #[2105, 2234, 2217, 474, 2137, 442, 3242, 442, 2105, 2234, 2217, 474, 250, 250, 250, 67, 2105, 3130, 3113, 3130, 2137, 442, 3130, 67, 2105, 2234, 3113, 67, 250, 67, 67, 67]
private theorem r75_32 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat75_32 (by decide +kernel)
private def dat75_64 : Array Nat := #[2105, 2385, 2217, 2234, 2137, 2385, 2234, 698, 2105, 2234, 2217, 2234, 250, 250, 250, 67, 2105, 2385, 3113, 3130, 2137, 2385, 3130, 67, 2105, 2234, 3113, 67, 250, 67, 67, 67]
private theorem r75_64 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat75_64 (by decide +kernel)
private def dat75_96 : Array Nat := #[2105, 2234, 2217, 2234, 2137, 442, 2234, 67, 2105, 2234, 2217, 67, 250, 67, 67, 67, 2105, 3130, 3113, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r75_96 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat75_96 (by decide +kernel)
private def dat75_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r75_128 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat75_128 (by decide +kernel)
private def dat75_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r75_160 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat75_160 (by decide +kernel)
private def dat75_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r75_192 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat75_192 (by decide +kernel)
private def dat75_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r75_224 : insertionInterval 8 (reps8[75]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat75_224 (by decide +kernel)
private theorem p75 : familyInterval 8 reps8 reps9 75 76 := singleton_family (join_interval (join_interval (join_interval r75_0 r75_32) (join_interval r75_64 r75_96)) (join_interval (join_interval r75_128 r75_160) (join_interval r75_192 r75_224)))
theorem residual_extension_8_75 : familyInterval 8 reps8 reps9 75 76 := p75
#print axioms residual_extension_8_75
end Erdos151.Order67.ResidualAtlas
