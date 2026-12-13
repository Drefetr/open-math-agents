import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat33_0 : Array Nat := #[2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 2217, 2225, 2217, 250, 2697, 3345, 2697, 250, 2153, 2161, 2153, 250, 2377, 2385, 2377, 250, 3345, 3345, 2410, 250, 3345, 3345, 4467729404386037478260852, 67]
private theorem r33_0 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat33_0 (by decide +kernel)
private def dat33_32 : Array Nat := #[2153, 2161, 2153, 250, 2697, 2290, 2697, 250, 2217, 2225, 2217, 250, 2697, 3903553569034587589841012, 2697, 67, 2153, 2161, 2153, 250, 490, 490, 490, 67, 490, 490, 490, 67, 490, 67, 67, 67]
private theorem r33_32 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat33_32 (by decide +kernel)
private def dat33_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r33_64 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat33_64 (by decide +kernel)
private def dat33_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r33_96 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat33_96 (by decide +kernel)
private def dat33_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r33_128 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat33_128 (by decide +kernel)
private def dat33_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r33_160 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat33_160 (by decide +kernel)
private def dat33_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r33_192 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat33_192 (by decide +kernel)
private def dat33_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r33_224 : insertionInterval 8 (reps8[33]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat33_224 (by decide +kernel)
private theorem p33 : familyInterval 8 reps8 reps9 33 34 := singleton_family (join_interval (join_interval (join_interval r33_0 r33_32) (join_interval r33_64 r33_96)) (join_interval (join_interval r33_128 r33_160) (join_interval r33_192 r33_224)))
theorem residual_extension_8_33 : familyInterval 8 reps8 reps9 33 34 := p33
#print axioms residual_extension_8_33
end Erdos151.Order67.ResidualAtlas
