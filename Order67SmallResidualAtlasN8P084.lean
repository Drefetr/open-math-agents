import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat84_0 : Array Nat := #[2105, 2609, 2217, 3393, 2137, 3393, 3393, 3393, 2105, 2609, 2217, 3457, 3457, 3457, 3457, 3457, 2105, 2609, 3393, 3393, 2137, 3393, 3393, 3393, 2105, 2609, 698, 698, 634, 634, 250, 67]
private theorem r84_0 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat84_0 (by decide +kernel)
private def dat84_32 : Array Nat := #[2105, 2609, 2217, 2618, 2137, 2618, 2618, 826, 2105, 2609, 2217, 2618, 634, 634, 634, 67, 2105, 2609, 698, 698, 2137, 2618, 698, 67, 2105, 2609, 698, 67, 634, 67, 67, 67]
private theorem r84_32 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat84_32 (by decide +kernel)
private def dat84_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r84_64 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat84_64 (by decide +kernel)
private def dat84_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r84_96 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat84_96 (by decide +kernel)
private def dat84_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r84_128 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat84_128 (by decide +kernel)
private def dat84_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r84_160 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat84_160 (by decide +kernel)
private def dat84_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r84_192 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat84_192 (by decide +kernel)
private def dat84_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r84_224 : insertionInterval 8 (reps8[84]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat84_224 (by decide +kernel)
private theorem p84 : familyInterval 8 reps8 reps9 84 85 := singleton_family (join_interval (join_interval (join_interval r84_0 r84_32) (join_interval r84_64 r84_96)) (join_interval (join_interval r84_128 r84_160) (join_interval r84_192 r84_224)))
theorem residual_extension_8_84 : familyInterval 8 reps8 reps9 84 85 := p84
#print axioms residual_extension_8_84
end Erdos151.Order67.ResidualAtlas
