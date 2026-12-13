import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat114_0 : Array Nat := #[2105, 2705, 2153, 2401, 2585, 2705, 2497, 2497, 2105, 2705, 634, 634, 2585, 2705, 634, 634, 2105, 2401, 2153, 2401, 2585, 698, 2666, 698, 2105, 698, 634, 250, 2585, 698, 634, 67]
private theorem r114_0 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat114_0 (by decide +kernel)
private def dat114_32 : Array Nat := #[2105, 2705, 2153, 1338, 2585, 2705, 3610, 1338, 2105, 2705, 634, 378, 2585, 2705, 634, 67, 2105, 698, 2153, 442, 2585, 698, 2618, 67, 2105, 698, 634, 67, 2585, 67, 67, 67]
private theorem r114_32 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat114_32 (by decide +kernel)
private def dat114_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r114_64 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat114_64 (by decide +kernel)
private def dat114_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r114_96 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat114_96 (by decide +kernel)
private def dat114_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r114_128 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat114_128 (by decide +kernel)
private def dat114_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r114_160 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat114_160 (by decide +kernel)
private def dat114_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r114_192 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat114_192 (by decide +kernel)
private def dat114_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r114_224 : insertionInterval 8 (reps8[114]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat114_224 (by decide +kernel)
private theorem p114 : familyInterval 8 reps8 reps9 114 115 := singleton_family (join_interval (join_interval (join_interval r114_0 r114_32) (join_interval r114_64 r114_96)) (join_interval (join_interval r114_128 r114_160) (join_interval r114_192 r114_224)))
theorem residual_extension_8_114 : familyInterval 8 reps8 reps9 114 115 := p114
#print axioms residual_extension_8_114
end Erdos151.Order67.ResidualAtlas
