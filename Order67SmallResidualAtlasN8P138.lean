import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat138_0 : Array Nat := #[2329, 2257, 2601, 2657, 2329, 2257, 2842, 2514, 2329, 2449, 2601, 858, 2329, 2449, 2842, 634, 2329, 2657, 2601, 2657, 2329, 1434, 2842, 1210, 2329, 474, 2601, 474, 2329, 474, 2842, 67]
private theorem r138_0 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat138_0 (by decide +kernel)
private def dat138_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r138_32 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat138_32 (by decide +kernel)
private def dat138_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r138_64 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat138_64 (by decide +kernel)
private def dat138_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r138_96 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat138_96 (by decide +kernel)
private def dat138_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r138_128 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat138_128 (by decide +kernel)
private def dat138_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r138_160 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat138_160 (by decide +kernel)
private def dat138_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r138_192 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat138_192 (by decide +kernel)
private def dat138_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r138_224 : insertionInterval 8 (reps8[138]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat138_224 (by decide +kernel)
private theorem p138 : familyInterval 8 reps8 reps9 138 139 := singleton_family (join_interval (join_interval (join_interval r138_0 r138_32) (join_interval r138_64 r138_96)) (join_interval (join_interval r138_128 r138_160) (join_interval r138_192 r138_224)))
theorem residual_extension_8_138 : familyInterval 8 reps8 reps9 138 139 := p138
#print axioms residual_extension_8_138
end Erdos151.Order67.ResidualAtlas
