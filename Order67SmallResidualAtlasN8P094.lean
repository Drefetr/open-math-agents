import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat94_0 : Array Nat := #[2105, 2385, 2217, 2721, 2137, 2385, 3209, 2881, 2105, 2721, 2217, 2721, 3209, 2898, 3209, 3746, 2105, 2385, 2881, 2881, 2137, 2385, 2881, 2881, 2105, 2674, 250, 250, 3130, 2898, 250, 67]
private theorem r94_0 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat94_0 (by decide +kernel)
private def dat94_32 : Array Nat := #[2105, 2721, 2217, 2721, 2137, 378, 3209, 378, 2105, 2721, 2217, 2721, 3209, 378, 3209, 67, 2105, 2170, 2170, 2170, 2137, 378, 2170, 67, 2105, 2170, 250, 67, 3130, 67, 67, 67]
private theorem r94_32 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat94_32 (by decide +kernel)
private def dat94_64 : Array Nat := #[2105, 2385, 2217, 634, 2137, 2385, 3209, 634, 2105, 634, 2217, 634, 3209, 634, 3209, 67, 2105, 2385, 2170, 634, 2137, 2385, 1210, 67, 2105, 634, 250, 67, 3130, 67, 67, 67]
private theorem r94_64 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat94_64 (by decide +kernel)
private def dat94_96 : Array Nat := #[2105, 634, 2217, 634, 2137, 378, 3209, 67, 2105, 634, 2217, 67, 3209, 67, 67, 67, 2105, 634, 2170, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r94_96 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat94_96 (by decide +kernel)
private def dat94_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r94_128 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat94_128 (by decide +kernel)
private def dat94_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r94_160 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat94_160 (by decide +kernel)
private def dat94_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r94_192 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat94_192 (by decide +kernel)
private def dat94_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r94_224 : insertionInterval 8 (reps8[94]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat94_224 (by decide +kernel)
private theorem p94 : familyInterval 8 reps8 reps9 94 95 := singleton_family (join_interval (join_interval (join_interval r94_0 r94_32) (join_interval r94_64 r94_96)) (join_interval (join_interval r94_128 r94_160) (join_interval r94_192 r94_224)))
theorem residual_extension_8_94 : familyInterval 8 reps8 reps9 94 95 := p94
#print axioms residual_extension_8_94
end Erdos151.Order67.ResidualAtlas
