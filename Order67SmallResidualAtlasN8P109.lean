import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat109_0 : Array Nat := #[2105, 3121, 2217, 3490, 2137, 2385, 2633, 3010, 2105, 3121, 2217, 3490, 2697, 3345, 2697, 746, 2105, 3121, 2633, 1458, 2137, 2385, 2633, 1458, 2105, 3121, 2730, 1458, 3345, 3345, 250, 67]
private theorem r109_0 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat109_0 (by decide +kernel)
private def dat109_32 : Array Nat := #[2105, 3121, 2217, 2730, 2137, 2730, 2633, 2730, 2105, 3121, 2217, 2730, 2697, 378, 2697, 67, 2105, 3121, 2633, 442, 2137, 970, 2633, 67, 2105, 3121, 2730, 67, 746, 67, 67, 67]
private theorem r109_32 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat109_32 (by decide +kernel)
private def dat109_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_64 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat109_64 (by decide +kernel)
private def dat109_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_96 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat109_96 (by decide +kernel)
private def dat109_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r109_128 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat109_128 (by decide +kernel)
private def dat109_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r109_160 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat109_160 (by decide +kernel)
private def dat109_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_192 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat109_192 (by decide +kernel)
private def dat109_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_224 : insertionInterval 8 (reps8[109]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat109_224 (by decide +kernel)
private theorem p109 : familyInterval 8 reps8 reps9 109 110 := singleton_family (join_interval (join_interval (join_interval r109_0 r109_32) (join_interval r109_64 r109_96)) (join_interval (join_interval r109_128 r109_160) (join_interval r109_192 r109_224)))
theorem residual_extension_8_109 : familyInterval 8 reps8 reps9 109 110 := p109
#print axioms residual_extension_8_109
end Erdos151.Order67.ResidualAtlas
