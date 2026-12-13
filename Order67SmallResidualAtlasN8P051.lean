import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat51_0 : Array Nat := #[2105, 2353, 2217, 2881, 2137, 2385, 3209, 2881, 2105, 2353, 2217, 3713, 3209, 3713, 3209, 3713, 2105, 2353, 2881, 2881, 2137, 2385, 2881, 2881, 2105, 2353, 250, 250, 3242, 4401571850277330440687676, 250, 67]
private theorem r51_0 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat51_0 (by decide +kernel)
private def dat51_32 : Array Nat := #[2105, 3713, 2217, 3713, 2137, 3713, 3209, 3713, 2105, 3713, 2217, 3713, 3209, 3713, 3209, 67, 2105, 378, 2170, 378, 2137, 378, 3108364221411814897483892, 67, 2105, 378, 250, 67, 3242, 67, 67, 67]
private theorem r51_32 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat51_32 (by decide +kernel)
private def dat51_64 : Array Nat := #[2105, 2353, 2217, 2170, 2137, 2385, 3209, 634, 2105, 2353, 2217, 3242, 3209, 1706, 3209, 67, 2105, 2353, 2170, 2170, 2137, 2385, 2170, 67, 2105, 2353, 250, 67, 3242, 67, 67, 67]
private theorem r51_64 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat51_64 (by decide +kernel)
private def dat51_96 : Array Nat := #[2105, 378, 2217, 378, 2137, 378, 3209, 67, 2105, 378, 2217, 67, 3209, 67, 67, 67, 2105, 378, 2170, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r51_96 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat51_96 (by decide +kernel)
private def dat51_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r51_128 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat51_128 (by decide +kernel)
private def dat51_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r51_160 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat51_160 (by decide +kernel)
private def dat51_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r51_192 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat51_192 (by decide +kernel)
private def dat51_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r51_224 : insertionInterval 8 (reps8[51]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat51_224 (by decide +kernel)
private theorem p51 : familyInterval 8 reps8 reps9 51 52 := singleton_family (join_interval (join_interval (join_interval r51_0 r51_32) (join_interval r51_64 r51_96)) (join_interval (join_interval r51_128 r51_160) (join_interval r51_192 r51_224)))
theorem residual_extension_8_51 : familyInterval 8 reps8 reps9 51 52 := p51
#print axioms residual_extension_8_51
end Erdos151.Order67.ResidualAtlas
