import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat11_0 : Array Nat := #[2105, 2833, 2153, 3841, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_0 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat11_0 (by decide +kernel)
private def dat11_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_32 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat11_32 (by decide +kernel)
private def dat11_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_64 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat11_64 (by decide +kernel)
private def dat11_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_96 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat11_96 (by decide +kernel)
private def dat11_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_128 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat11_128 (by decide +kernel)
private def dat11_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_160 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat11_160 (by decide +kernel)
private def dat11_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_192 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat11_192 (by decide +kernel)
private def dat11_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r11_224 : insertionInterval 8 (reps8[11]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat11_224 (by decide +kernel)
private theorem p11 : familyInterval 8 reps8 reps9 11 12 := singleton_family (join_interval (join_interval (join_interval r11_0 r11_32) (join_interval r11_64 r11_96)) (join_interval (join_interval r11_128 r11_160) (join_interval r11_192 r11_224)))
theorem residual_extension_8_11 : familyInterval 8 reps8 reps9 11 12 := p11
#print axioms residual_extension_8_11
end Erdos151.Order67.ResidualAtlas
