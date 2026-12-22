import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat24_0 : Array Nat := #[2105, 2609, 2153, 2786, 2201, 3522, 2249, 3522, 2105, 2609, 250, 250, 2201, 4359088122690374457624612, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_0 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat24_0 (by decide +kernel)
private def dat24_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_32 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat24_32 (by decide +kernel)
private def dat24_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_64 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat24_64 (by decide +kernel)
private def dat24_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_96 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat24_96 (by decide +kernel)
private def dat24_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_128 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat24_128 (by decide +kernel)
private def dat24_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_160 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat24_160 (by decide +kernel)
private def dat24_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_192 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat24_192 (by decide +kernel)
private def dat24_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_224 : insertionInterval 8 (reps8[24]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat24_224 (by decide +kernel)
private theorem p24 : familyInterval 8 reps8 reps9 24 25 := singleton_family (join_interval (join_interval (join_interval r24_0 r24_32) (join_interval r24_64 r24_96)) (join_interval (join_interval r24_128 r24_160) (join_interval r24_192 r24_224)))
theorem residual_extension_8_24 : familyInterval 8 reps8 reps9 24 25 := p24
#print axioms residual_extension_8_24
end Erdos151.Order67.ResidualAtlas
