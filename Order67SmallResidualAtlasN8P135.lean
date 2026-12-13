import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat135_0 : Array Nat := #[2105, 2609, 2345, 4470321142910093390647500, 2137, 2641, 2249, 4470921263076748317229236, 2105, 2609, 2345, 2057370014567055388379260, 2441, 634, 2441, 634, 2105, 2609, 2345, 1242, 2137, 2641, 1210, 1210, 2105, 2609, 2345, 1242, 634, 634, 250, 67]
private theorem r135_0 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat135_0 (by decide +kernel)
private def dat135_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r135_32 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat135_32 (by decide +kernel)
private def dat135_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r135_64 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat135_64 (by decide +kernel)
private def dat135_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r135_96 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat135_96 (by decide +kernel)
private def dat135_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r135_128 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat135_128 (by decide +kernel)
private def dat135_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r135_160 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat135_160 (by decide +kernel)
private def dat135_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r135_192 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat135_192 (by decide +kernel)
private def dat135_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r135_224 : insertionInterval 8 (reps8[135]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat135_224 (by decide +kernel)
private theorem p135 : familyInterval 8 reps8 reps9 135 136 := singleton_family (join_interval (join_interval (join_interval r135_0 r135_32) (join_interval r135_64 r135_96)) (join_interval (join_interval r135_128 r135_160) (join_interval r135_192 r135_224)))
theorem residual_extension_8_135 : familyInterval 8 reps8 reps9 135 136 := p135
#print axioms residual_extension_8_135
end Erdos151.Order67.ResidualAtlas
