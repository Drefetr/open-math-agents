import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat27_0 : Array Nat := #[2137, 3617, 2153, 3617, 2137, 3970, 250, 250, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_0 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat27_0 (by decide +kernel)
private def dat27_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_32 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat27_32 (by decide +kernel)
private def dat27_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_64 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat27_64 (by decide +kernel)
private def dat27_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_96 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat27_96 (by decide +kernel)
private def dat27_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_128 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat27_128 (by decide +kernel)
private def dat27_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_160 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat27_160 (by decide +kernel)
private def dat27_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_192 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat27_192 (by decide +kernel)
private def dat27_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r27_224 : insertionInterval 8 (reps8[27]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat27_224 (by decide +kernel)
private theorem p27 : familyInterval 8 reps8 reps9 27 28 := singleton_family (join_interval (join_interval (join_interval r27_0 r27_32) (join_interval r27_64 r27_96)) (join_interval (join_interval r27_128 r27_160) (join_interval r27_192 r27_224)))
theorem residual_extension_8_27 : familyInterval 8 reps8 reps9 27 28 := p27
#print axioms residual_extension_8_27
end Erdos151.Order67.ResidualAtlas
