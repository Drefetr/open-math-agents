import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat92_0 : Array Nat := #[2105, 2353, 2153, 3457, 2585, 3345, 2249, 3457, 2105, 2353, 3457, 3457, 2585, 3345, 3457, 3457, 2105, 2353, 2153, 1458, 2585, 3345, 2633, 1458, 2105, 2353, 250, 250, 2585, 3345, 250, 67]
private theorem r92_0 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat92_0 (by decide +kernel)
private def dat92_32 : Array Nat := #[2105, 2618, 2153, 2282, 2585, 2762, 2249, 2762, 2105, 2618, 634, 378, 2585, 490, 634, 67, 2105, 2618, 2153, 442, 2585, 2618, 2633, 67, 2105, 2618, 250, 67, 2585, 67, 67, 67]
private theorem r92_32 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat92_32 (by decide +kernel)
private def dat92_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r92_64 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat92_64 (by decide +kernel)
private def dat92_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r92_96 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat92_96 (by decide +kernel)
private def dat92_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r92_128 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat92_128 (by decide +kernel)
private def dat92_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r92_160 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat92_160 (by decide +kernel)
private def dat92_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r92_192 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat92_192 (by decide +kernel)
private def dat92_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r92_224 : insertionInterval 8 (reps8[92]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat92_224 (by decide +kernel)
private theorem p92 : familyInterval 8 reps8 reps9 92 93 := singleton_family (join_interval (join_interval (join_interval r92_0 r92_32) (join_interval r92_64 r92_96)) (join_interval (join_interval r92_128 r92_160) (join_interval r92_192 r92_224)))
theorem residual_extension_8_92 : familyInterval 8 reps8 reps9 92 93 := p92
#print axioms residual_extension_8_92
end Erdos151.Order67.ResidualAtlas
