import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat140_0 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3209, 634, 2201, 2449, 2601, 3757835383085666902081740, 2201, 2449, 3209, 634, 2137, 2385, 2153, 2401, 2137, 2385, 250, 250, 2585, 2898, 2601, 2914, 2585, 1258, 250, 67]
private theorem r140_0 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat140_0 (by decide +kernel)
private def dat140_32 : Array Nat := #[2137, 474, 2153, 474, 2137, 474, 3209, 378, 2201, 474, 2601, 474, 2201, 474, 3209, 67, 2137, 474, 2153, 474, 2137, 474, 250, 67, 2585, 474, 2601, 67, 2585, 67, 67, 67]
private theorem r140_32 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat140_32 (by decide +kernel)
private def dat140_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r140_64 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat140_64 (by decide +kernel)
private def dat140_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r140_96 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat140_96 (by decide +kernel)
private def dat140_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r140_128 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat140_128 (by decide +kernel)
private def dat140_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r140_160 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat140_160 (by decide +kernel)
private def dat140_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r140_192 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat140_192 (by decide +kernel)
private def dat140_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r140_224 : insertionInterval 8 (reps8[140]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat140_224 (by decide +kernel)
private theorem p140 : familyInterval 8 reps8 reps9 140 141 := singleton_family (join_interval (join_interval (join_interval r140_0 r140_32) (join_interval r140_64 r140_96)) (join_interval (join_interval r140_128 r140_160) (join_interval r140_192 r140_224)))
theorem residual_extension_8_140 : familyInterval 8 reps8 reps9 140 141 := p140
#print axioms residual_extension_8_140
end Erdos151.Order67.ResidualAtlas
