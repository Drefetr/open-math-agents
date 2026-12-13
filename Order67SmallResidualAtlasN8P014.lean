import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat14_0 : Array Nat := #[2153, 2161, 2153, 2657, 2441, 2449, 2441, 3457, 2441, 2449, 2441, 3457, 2441, 2449, 2441, 3457, 2153, 2161, 2153, 2657, 2170, 2674, 2666, 2666, 2170, 2674, 2666, 2666, 250, 250, 250, 67]
private theorem r14_0 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat14_0 (by decide +kernel)
private def dat14_32 : Array Nat := #[2153, 2161, 2153, 2657, 2170, 2674, 2666, 2666, 2170, 2674, 2666, 2666, 378, 378, 378, 67, 2153, 2161, 2153, 2657, 2170, 442, 442, 67, 2170, 474, 474, 67, 250, 67, 67, 67]
private theorem r14_32 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat14_32 (by decide +kernel)
private def dat14_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r14_64 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat14_64 (by decide +kernel)
private def dat14_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r14_96 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat14_96 (by decide +kernel)
private def dat14_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r14_128 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat14_128 (by decide +kernel)
private def dat14_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r14_160 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat14_160 (by decide +kernel)
private def dat14_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r14_192 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat14_192 (by decide +kernel)
private def dat14_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r14_224 : insertionInterval 8 (reps8[14]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat14_224 (by decide +kernel)
private theorem p14 : familyInterval 8 reps8 reps9 14 15 := singleton_family (join_interval (join_interval (join_interval r14_0 r14_32) (join_interval r14_64 r14_96)) (join_interval (join_interval r14_128 r14_160) (join_interval r14_192 r14_224)))
theorem residual_extension_8_14 : familyInterval 8 reps8 reps9 14 15 := p14
#print axioms residual_extension_8_14
end Erdos151.Order67.ResidualAtlas
