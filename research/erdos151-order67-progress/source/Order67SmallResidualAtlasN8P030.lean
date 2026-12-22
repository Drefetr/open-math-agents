import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat30_0 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 2697, 2705, 2697, 250, 2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 3337, 3345, 3337, 250, 3337, 3345, 3337, 67]
private theorem r30_0 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat30_0 (by decide +kernel)
private def dat30_32 : Array Nat := #[2153, 2161, 2153, 250, 2697, 2705, 2697, 250, 2217, 2225, 2217, 250, 2697, 2705, 2697, 67, 2153, 2161, 2153, 250, 3593, 3601, 3593, 67, 3593, 3601, 3593, 67, 3593, 67, 67, 67]
private theorem r30_32 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat30_32 (by decide +kernel)
private def dat30_64 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 3337, 3345, 3337, 67, 2153, 2161, 2153, 250, 2377, 2385, 2377, 67, 3337, 3345, 3337, 67, 3337, 67, 67, 67]
private theorem r30_64 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat30_64 (by decide +kernel)
private def dat30_96 : Array Nat := #[2153, 2161, 2153, 250, 2848, 2848, 2848, 67, 2217, 2225, 2217, 67, 2848, 67, 67, 67, 2153, 2161, 2153, 67, 2848, 67, 67, 67, 490, 67, 67, 67, 67, 67, 67, 67]
private theorem r30_96 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat30_96 (by decide +kernel)
private def dat30_128 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 2697, 2705, 2697, 67, 2153, 2161, 2153, 250, 2377, 2385, 2377, 67, 3264, 3264, 3264, 67, 3264, 67, 67, 67]
private theorem r30_128 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat30_128 (by decide +kernel)
private def dat30_160 : Array Nat := #[2153, 2161, 2153, 250, 2697, 2705, 2697, 67, 2217, 2225, 2217, 67, 2697, 67, 67, 67, 2153, 2161, 2153, 67, 490, 67, 67, 67, 3264, 67, 67, 67, 67, 67, 67, 67]
private theorem r30_160 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat30_160 (by decide +kernel)
private def dat30_192 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 67, 2217, 2225, 2217, 67, 746, 67, 67, 67, 2153, 2161, 2153, 67, 2377, 67, 67, 67, 3264, 67, 67, 67, 67, 67, 67, 67]
private theorem r30_192 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat30_192 (by decide +kernel)
private def dat30_224 : Array Nat := #[2153, 2161, 2153, 67, 2848, 67, 67, 67, 2217, 67, 67, 67, 67, 67, 67, 67, 2153, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r30_224 : insertionInterval 8 (reps8[30]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat30_224 (by decide +kernel)
private theorem p30 : familyInterval 8 reps8 reps9 30 31 := singleton_family (join_interval (join_interval (join_interval r30_0 r30_32) (join_interval r30_64 r30_96)) (join_interval (join_interval r30_128 r30_160) (join_interval r30_192 r30_224)))
theorem residual_extension_8_30 : familyInterval 8 reps8 reps9 30 31 := p30
#print axioms residual_extension_8_30
end Erdos151.Order67.ResidualAtlas
