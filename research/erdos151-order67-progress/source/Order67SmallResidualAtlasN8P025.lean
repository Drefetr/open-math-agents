import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat25_0 : Array Nat := #[2137, 2161, 2825, 3841, 2137, 3841, 2825, 3841, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_0 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat25_0 (by decide +kernel)
private def dat25_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_32 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat25_32 (by decide +kernel)
private def dat25_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_64 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat25_64 (by decide +kernel)
private def dat25_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_96 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat25_96 (by decide +kernel)
private def dat25_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_128 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat25_128 (by decide +kernel)
private def dat25_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_160 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat25_160 (by decide +kernel)
private def dat25_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_192 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat25_192 (by decide +kernel)
private def dat25_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r25_224 : insertionInterval 8 (reps8[25]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat25_224 (by decide +kernel)
private theorem p25 : familyInterval 8 reps8 reps9 25 26 := singleton_family (join_interval (join_interval (join_interval r25_0 r25_32) (join_interval r25_64 r25_96)) (join_interval (join_interval r25_128 r25_160) (join_interval r25_192 r25_224)))
theorem residual_extension_8_25 : familyInterval 8 reps8 reps9 25 26 := p25
#print axioms residual_extension_8_25
end Erdos151.Order67.ResidualAtlas
