import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat74_0 : Array Nat := #[2137, 3601, 2153, 3617, 2137, 3601, 2441, 1650, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_0 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat74_0 (by decide +kernel)
private def dat74_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_32 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat74_32 (by decide +kernel)
private def dat74_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_64 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat74_64 (by decide +kernel)
private def dat74_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_96 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat74_96 (by decide +kernel)
private def dat74_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_128 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat74_128 (by decide +kernel)
private def dat74_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_160 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat74_160 (by decide +kernel)
private def dat74_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_192 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat74_192 (by decide +kernel)
private def dat74_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r74_224 : insertionInterval 8 (reps8[74]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat74_224 (by decide +kernel)
private theorem p74 : familyInterval 8 reps8 reps9 74 75 := singleton_family (join_interval (join_interval (join_interval r74_0 r74_32) (join_interval r74_64 r74_96)) (join_interval (join_interval r74_128 r74_160) (join_interval r74_192 r74_224)))
theorem residual_extension_8_74 : familyInterval 8 reps8 reps9 74 75 := p74
#print axioms residual_extension_8_74
end Erdos151.Order67.ResidualAtlas
