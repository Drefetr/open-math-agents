import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat122_0 : Array Nat := #[2105, 3153, 2345, 2465, 2137, 3153, 2633, 1259599177584496120928332, 2105, 2465, 2345, 2465, 634, 634, 634, 634, 2105, 3153, 2345, 442, 2137, 3153, 2633, 442, 2105, 2362, 2345, 442, 634, 634, 634, 67]
private theorem r122_0 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat122_0 (by decide +kernel)
private def dat122_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r122_32 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat122_32 (by decide +kernel)
private def dat122_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r122_64 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat122_64 (by decide +kernel)
private def dat122_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r122_96 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat122_96 (by decide +kernel)
private def dat122_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r122_128 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat122_128 (by decide +kernel)
private def dat122_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r122_160 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat122_160 (by decide +kernel)
private def dat122_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r122_192 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat122_192 (by decide +kernel)
private def dat122_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r122_224 : insertionInterval 8 (reps8[122]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat122_224 (by decide +kernel)
private theorem p122 : familyInterval 8 reps8 reps9 122 123 := singleton_family (join_interval (join_interval (join_interval r122_0 r122_32) (join_interval r122_64 r122_96)) (join_interval (join_interval r122_128 r122_160) (join_interval r122_192 r122_224)))
theorem residual_extension_8_122 : familyInterval 8 reps8 reps9 122 123 := p122
#print axioms residual_extension_8_122
end Erdos151.Order67.ResidualAtlas
