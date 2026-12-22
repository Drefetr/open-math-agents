import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat38_0 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 2697, 2705, 2697, 250, 2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 3337, 2418, 3337, 250, 3337, 5105499775143179591909516, 3337, 67]
private theorem r38_0 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat38_0 (by decide +kernel)
private def dat38_32 : Array Nat := #[2153, 2161, 2153, 250, 2697, 2705, 2697, 250, 2217, 2225, 2217, 250, 2697, 2705, 2697, 67, 2153, 2161, 2153, 250, 3593, 490, 3593, 67, 3593, 490, 3593, 67, 3593, 67, 67, 67]
private theorem r38_32 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat38_32 (by decide +kernel)
private def dat38_64 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 3337, 746, 3337, 67, 2153, 2161, 2153, 250, 2377, 2385, 2377, 67, 3337, 746, 3337, 67, 3337, 67, 67, 67]
private theorem r38_64 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat38_64 (by decide +kernel)
private def dat38_96 : Array Nat := #[2153, 2161, 2153, 250, 2848, 2848, 2848, 67, 2217, 2225, 2217, 67, 2848, 67, 67, 67, 2153, 2161, 2153, 67, 2848, 67, 67, 67, 490, 67, 67, 67, 67, 67, 67, 67]
private theorem r38_96 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat38_96 (by decide +kernel)
private def dat38_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r38_128 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat38_128 (by decide +kernel)
private def dat38_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r38_160 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat38_160 (by decide +kernel)
private def dat38_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r38_192 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat38_192 (by decide +kernel)
private def dat38_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r38_224 : insertionInterval 8 (reps8[38]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat38_224 (by decide +kernel)
private theorem p38 : familyInterval 8 reps8 reps9 38 39 := singleton_family (join_interval (join_interval (join_interval r38_0 r38_32) (join_interval r38_64 r38_96)) (join_interval (join_interval r38_128 r38_160) (join_interval r38_192 r38_224)))
theorem residual_extension_8_38 : familyInterval 8 reps8 reps9 38 39 := p38
#print axioms residual_extension_8_38
end Erdos151.Order67.ResidualAtlas
