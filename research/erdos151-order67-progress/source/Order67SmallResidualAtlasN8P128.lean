import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat128_0 : Array Nat := #[2105, 2353, 2601, 2978, 2137, 2385, 3145, 3522, 2105, 2353, 2601, 2978, 2697, 2866, 2697, 2978, 2105, 2353, 2601, 698, 2137, 2385, 3145, 698, 2105, 2353, 2601, 698, 2272, 2272, 2272, 67]
private theorem r128_0 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat128_0 (by decide +kernel)
private def dat128_32 : Array Nat := #[2105, 378, 2601, 378, 2137, 378, 3145, 378, 2105, 378, 2601, 378, 2697, 378, 2697, 67, 2105, 378, 2601, 378, 2137, 378, 3145, 67, 2105, 378, 2601, 67, 2272, 67, 67, 67]
private theorem r128_32 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat128_32 (by decide +kernel)
private def dat128_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r128_64 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat128_64 (by decide +kernel)
private def dat128_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r128_96 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat128_96 (by decide +kernel)
private def dat128_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r128_128 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat128_128 (by decide +kernel)
private def dat128_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r128_160 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat128_160 (by decide +kernel)
private def dat128_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r128_192 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat128_192 (by decide +kernel)
private def dat128_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r128_224 : insertionInterval 8 (reps8[128]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat128_224 (by decide +kernel)
private theorem p128 : familyInterval 8 reps8 reps9 128 129 := singleton_family (join_interval (join_interval (join_interval r128_0 r128_32) (join_interval r128_64 r128_96)) (join_interval (join_interval r128_128 r128_160) (join_interval r128_192 r128_224)))
theorem residual_extension_8_128 : familyInterval 8 reps8 reps9 128 129 := p128
#print axioms residual_extension_8_128
end Erdos151.Order67.ResidualAtlas
