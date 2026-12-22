import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat147_0 : Array Nat := #[2217, 2225, 2217, 2730, 2377, 2385, 2377, 2890, 2217, 2225, 2217, 2730, 2441, 2449, 2441, 2730, 2601, 3121, 2601, 2890, 2377, 2385, 2377, 2890, 2601, 3121, 2601, 474, 746, 746, 746, 67]
private theorem r147_0 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat147_0 (by decide +kernel)
private def dat147_32 : Array Nat := #[2217, 2225, 2217, 2730, 2633, 3153, 2633, 442, 2217, 2225, 2217, 2730, 874, 874, 874, 67, 2601, 3121, 2601, 3193408683873536653234316, 2633, 3153, 2633, 67, 2601, 3121, 2601, 67, 490, 67, 67, 67]
private theorem r147_32 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat147_32 (by decide +kernel)
private def dat147_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_64 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat147_64 (by decide +kernel)
private def dat147_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_96 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat147_96 (by decide +kernel)
private def dat147_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r147_128 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat147_128 (by decide +kernel)
private def dat147_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r147_160 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat147_160 (by decide +kernel)
private def dat147_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_192 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat147_192 (by decide +kernel)
private def dat147_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_224 : insertionInterval 8 (reps8[147]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat147_224 (by decide +kernel)
private theorem p147 : familyInterval 8 reps8 reps9 147 148 := singleton_family (join_interval (join_interval (join_interval r147_0 r147_32) (join_interval r147_64 r147_96)) (join_interval (join_interval r147_128 r147_160) (join_interval r147_192 r147_224)))
theorem residual_extension_8_147 : familyInterval 8 reps8 reps9 147 148 := p147
#print axioms residual_extension_8_147
end Erdos151.Order67.ResidualAtlas
