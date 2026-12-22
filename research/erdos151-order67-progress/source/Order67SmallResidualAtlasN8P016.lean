import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat16_0 : Array Nat := #[2105, 2225, 2345, 3490, 2137, 2257, 2633, 3778, 2105, 2225, 2345, 3490, 2362, 2482, 3490, 3490, 2105, 250, 2345, 250, 2137, 250, 2633, 250, 2105, 250, 2345, 250, 2362, 250, 4402178926359238392446996, 67]
private theorem r16_0 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat16_0 (by decide +kernel)
private def dat16_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r16_32 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat16_32 (by decide +kernel)
private def dat16_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r16_64 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat16_64 (by decide +kernel)
private def dat16_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r16_96 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat16_96 (by decide +kernel)
private def dat16_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r16_128 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat16_128 (by decide +kernel)
private def dat16_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r16_160 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat16_160 (by decide +kernel)
private def dat16_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r16_192 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat16_192 (by decide +kernel)
private def dat16_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r16_224 : insertionInterval 8 (reps8[16]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat16_224 (by decide +kernel)
private theorem p16 : familyInterval 8 reps8 reps9 16 17 := singleton_family (join_interval (join_interval (join_interval r16_0 r16_32) (join_interval r16_64 r16_96)) (join_interval (join_interval r16_128 r16_160) (join_interval r16_192 r16_224)))
theorem residual_extension_8_16 : familyInterval 8 reps8 reps9 16 17 := p16
#print axioms residual_extension_8_16
end Erdos151.Order67.ResidualAtlas
