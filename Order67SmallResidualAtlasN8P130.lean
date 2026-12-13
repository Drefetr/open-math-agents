import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat130_0 : Array Nat := #[2137, 3217, 2825, 2849, 2137, 3217, 2825, 2266, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_0 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat130_0 (by decide +kernel)
private def dat130_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_32 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat130_32 (by decide +kernel)
private def dat130_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_64 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat130_64 (by decide +kernel)
private def dat130_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_96 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat130_96 (by decide +kernel)
private def dat130_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_128 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat130_128 (by decide +kernel)
private def dat130_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_160 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat130_160 (by decide +kernel)
private def dat130_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_192 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat130_192 (by decide +kernel)
private def dat130_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r130_224 : insertionInterval 8 (reps8[130]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat130_224 (by decide +kernel)
private theorem p130 : familyInterval 8 reps8 reps9 130 131 := singleton_family (join_interval (join_interval (join_interval r130_0 r130_32) (join_interval r130_64 r130_96)) (join_interval (join_interval r130_128 r130_160) (join_interval r130_192 r130_224)))
theorem residual_extension_8_130 : familyInterval 8 reps8 reps9 130 131 := p130
#print axioms residual_extension_8_130
end Erdos151.Order67.ResidualAtlas
