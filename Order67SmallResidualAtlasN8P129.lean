import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat129_0 : Array Nat := #[2105, 2609, 2217, 3233, 2137, 2641, 2377, 2881, 2105, 2609, 2217, 3233, 2441, 634, 2441, 634, 2105, 2609, 2377, 2881, 2137, 2641, 2377, 2881, 2105, 2609, 1210, 1210, 634, 634, 250, 67]
private theorem r129_0 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat129_0 (by decide +kernel)
private def dat129_32 : Array Nat := #[2105, 2609, 2217, 3233, 2137, 2641, 826, 826, 2105, 2609, 2217, 3233, 634, 634, 378, 67, 2105, 2609, 1210, 1210, 2137, 2641, 442, 67, 2105, 2609, 1210, 67, 634, 67, 67, 67]
private theorem r129_32 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat129_32 (by decide +kernel)
private def dat129_64 : Array Nat := #[2105, 3121, 2217, 3233, 2137, 4468171610722395242367132, 2377, 5114960576952496696098908, 2105, 3121, 2217, 3233, 2441, 634, 2441, 67, 2105, 3121, 2377, 698, 2137, 2702126449982598876235884, 2377, 67, 2105, 3121, 698, 67, 634, 67, 67, 67]
private theorem r129_64 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat129_64 (by decide +kernel)
private def dat129_96 : Array Nat := #[2105, 3121, 2217, 3233, 2137, 3130, 826, 67, 2105, 3121, 2217, 67, 634, 67, 67, 67, 2105, 3121, 698, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r129_96 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat129_96 (by decide +kernel)
private def dat129_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r129_128 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat129_128 (by decide +kernel)
private def dat129_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r129_160 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat129_160 (by decide +kernel)
private def dat129_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r129_192 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat129_192 (by decide +kernel)
private def dat129_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r129_224 : insertionInterval 8 (reps8[129]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat129_224 (by decide +kernel)
private theorem p129 : familyInterval 8 reps8 reps9 129 130 := singleton_family (join_interval (join_interval (join_interval r129_0 r129_32) (join_interval r129_64 r129_96)) (join_interval (join_interval r129_128 r129_160) (join_interval r129_192 r129_224)))
theorem residual_extension_8_129 : familyInterval 8 reps8 reps9 129 130 := p129
#print axioms residual_extension_8_129
end Erdos151.Order67.ResidualAtlas
