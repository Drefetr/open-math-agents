import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat90_0 : Array Nat := #[2105, 2353, 2153, 2401, 2585, 3345, 2249, 4462830314806616026945732, 2105, 2353, 2697, 634, 2585, 3345, 2697, 634, 2105, 2353, 2153, 2401, 2585, 3345, 698, 698, 2105, 2353, 634, 634, 2585, 3345, 250, 67]
private theorem r90_0 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat90_0 (by decide +kernel)
private def dat90_32 : Array Nat := #[2105, 2618, 2153, 2666, 2585, 2762, 2249, 2762, 2105, 2618, 2697, 378, 2585, 2020014312859401283700852, 2697, 67, 2105, 2618, 2153, 2618, 2585, 2618, 698, 67, 2105, 2618, 634, 67, 2585, 67, 67, 67]
private theorem r90_32 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat90_32 (by decide +kernel)
private def dat90_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_64 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat90_64 (by decide +kernel)
private def dat90_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_96 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat90_96 (by decide +kernel)
private def dat90_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r90_128 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat90_128 (by decide +kernel)
private def dat90_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r90_160 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat90_160 (by decide +kernel)
private def dat90_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_192 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat90_192 (by decide +kernel)
private def dat90_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_224 : insertionInterval 8 (reps8[90]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat90_224 (by decide +kernel)
private theorem p90 : familyInterval 8 reps8 reps9 90 91 := singleton_family (join_interval (join_interval (join_interval r90_0 r90_32) (join_interval r90_64 r90_96)) (join_interval (join_interval r90_128 r90_160) (join_interval r90_192 r90_224)))
theorem residual_extension_8_90 : familyInterval 8 reps8 reps9 90 91 := p90
#print axioms residual_extension_8_90
end Erdos151.Order67.ResidualAtlas
