import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat136_0 : Array Nat := #[2137, 2257, 2345, 3233, 2137, 2257, 2633, 1458, 2329, 3217, 2345, 3233, 2329, 3217, 378, 378, 2137, 474, 2345, 474, 2137, 474, 2633, 442, 2329, 474, 2345, 474, 2329, 474, 378, 67]
private theorem r136_0 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat136_0 (by decide +kernel)
private def dat136_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r136_32 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat136_32 (by decide +kernel)
private def dat136_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r136_64 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat136_64 (by decide +kernel)
private def dat136_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r136_96 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat136_96 (by decide +kernel)
private def dat136_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r136_128 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat136_128 (by decide +kernel)
private def dat136_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r136_160 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat136_160 (by decide +kernel)
private def dat136_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r136_192 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat136_192 (by decide +kernel)
private def dat136_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r136_224 : insertionInterval 8 (reps8[136]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat136_224 (by decide +kernel)
private theorem p136 : familyInterval 8 reps8 reps9 136 137 := singleton_family (join_interval (join_interval (join_interval r136_0 r136_32) (join_interval r136_64 r136_96)) (join_interval (join_interval r136_128 r136_160) (join_interval r136_192 r136_224)))
theorem residual_extension_8_136 : familyInterval 8 reps8 reps9 136 137 := p136
#print axioms residual_extension_8_136
end Erdos151.Order67.ResidualAtlas
