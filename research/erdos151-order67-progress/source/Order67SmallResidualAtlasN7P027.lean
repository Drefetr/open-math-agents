import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat27_0 : Array Nat := #[1146, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r27_0 : insertionInterval 7 (reps7[27]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat27_0 (by decide +kernel)
private def dat27_32 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r27_32 : insertionInterval 7 (reps7[27]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat27_32 (by decide +kernel)
private def dat27_64 : Array Nat := #[51, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r27_64 : insertionInterval 7 (reps7[27]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat27_64 (by decide +kernel)
private def dat27_96 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r27_96 : insertionInterval 7 (reps7[27]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat27_96 (by decide +kernel)
private theorem p27 : familyInterval 7 reps7 reps8 27 28 := singleton_family (join_interval (join_interval r27_0 r27_32) (join_interval r27_64 r27_96))
theorem residual_extension_7_27 : familyInterval 7 reps7 reps8 27 28 := p27
#print axioms residual_extension_7_27
end Erdos151.Order67.ResidualAtlas
