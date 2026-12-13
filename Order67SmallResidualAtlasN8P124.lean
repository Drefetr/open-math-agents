import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat124_0 : Array Nat := #[2105, 2353, 3145, 2849, 2137, 2945, 3145, 2945, 2105, 2353, 3209, 2849, 3209, 2945, 3209, 2945, 2105, 2353, 3145, 2849, 2137, 2674, 3145, 1242, 2105, 2353, 2849, 2849, 2272, 2272, 2272, 67]
private theorem r124_0 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat124_0 (by decide +kernel)
private def dat124_32 : Array Nat := #[2105, 2170, 3145, 3274, 2137, 3162, 3145, 3274, 2105, 378, 3209, 378, 3209, 378, 3209, 67, 2105, 2170, 3145, 2170, 2137, 2170, 3145, 67, 2105, 378, 2170, 67, 2272, 67, 67, 67]
private theorem r124_32 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat124_32 (by decide +kernel)
private def dat124_64 : Array Nat := #[2105, 2353, 3145, 634, 2137, 634, 3145, 634, 2105, 2353, 3209, 634, 3209, 634, 3209, 67, 2105, 2353, 3145, 634, 2137, 634, 3145, 67, 2105, 2353, 2170, 67, 2272, 67, 67, 67]
private theorem r124_64 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat124_64 (by decide +kernel)
private def dat124_96 : Array Nat := #[2105, 634, 3145, 634, 2137, 634, 3145, 67, 2105, 378, 3209, 67, 3209, 67, 67, 67, 2105, 634, 3145, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r124_96 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat124_96 (by decide +kernel)
private def dat124_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r124_128 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat124_128 (by decide +kernel)
private def dat124_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r124_160 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat124_160 (by decide +kernel)
private def dat124_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r124_192 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat124_192 (by decide +kernel)
private def dat124_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r124_224 : insertionInterval 8 (reps8[124]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat124_224 (by decide +kernel)
private theorem p124 : familyInterval 8 reps8 reps9 124 125 := singleton_family (join_interval (join_interval (join_interval r124_0 r124_32) (join_interval r124_64 r124_96)) (join_interval (join_interval r124_128 r124_160) (join_interval r124_192 r124_224)))
theorem residual_extension_8_124 : familyInterval 8 reps8 reps9 124 125 := p124
#print axioms residual_extension_8_124
end Erdos151.Order67.ResidualAtlas
