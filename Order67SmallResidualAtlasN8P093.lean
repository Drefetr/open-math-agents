import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat93_0 : Array Nat := #[2153, 2161, 2153, 3457, 2633, 2641, 2633, 3457, 2345, 3217, 2345, 3457, 2441, 3217, 2441, 3457, 2153, 2161, 2153, 634, 2633, 2641, 2633, 634, 2345, 2674, 2345, 250, 2666, 2674, 2666, 67]
private theorem r93_0 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat93_0 (by decide +kernel)
private def dat93_32 : Array Nat := #[2153, 2161, 2153, 634, 2633, 2641, 2633, 634, 3217, 3217, 2666, 378, 3217, 3217, 1458, 67, 2153, 2161, 2153, 634, 2633, 2641, 2633, 67, 490, 490, 490, 67, 490, 67, 67, 67]
private theorem r93_32 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat93_32 (by decide +kernel)
private def dat93_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r93_64 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat93_64 (by decide +kernel)
private def dat93_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r93_96 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat93_96 (by decide +kernel)
private def dat93_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r93_128 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat93_128 (by decide +kernel)
private def dat93_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r93_160 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat93_160 (by decide +kernel)
private def dat93_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r93_192 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat93_192 (by decide +kernel)
private def dat93_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r93_224 : insertionInterval 8 (reps8[93]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat93_224 (by decide +kernel)
private theorem p93 : familyInterval 8 reps8 reps9 93 94 := singleton_family (join_interval (join_interval (join_interval r93_0 r93_32) (join_interval r93_64 r93_96)) (join_interval (join_interval r93_128 r93_160) (join_interval r93_192 r93_224)))
theorem residual_extension_8_93 : familyInterval 8 reps8 reps9 93 94 := p93
#print axioms residual_extension_8_93
end Erdos151.Order67.ResidualAtlas
