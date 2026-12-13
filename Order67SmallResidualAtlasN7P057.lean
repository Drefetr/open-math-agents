import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat57_0 : Array Nat := #[1081, 1809, 1225, 1986, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r57_0 : insertionInterval 7 (reps7[57]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat57_0 (by decide +kernel)
private def dat57_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r57_32 : insertionInterval 7 (reps7[57]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat57_32 (by decide +kernel)
private def dat57_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r57_64 : insertionInterval 7 (reps7[57]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat57_64 (by decide +kernel)
private def dat57_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r57_96 : insertionInterval 7 (reps7[57]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat57_96 (by decide +kernel)
private theorem p57 : familyInterval 7 reps7 reps8 57 58 := singleton_family (join_interval (join_interval r57_0 r57_32) (join_interval r57_64 r57_96))
theorem residual_extension_7_57 : familyInterval 7 reps7 reps8 57 58 := p57
#print axioms residual_extension_7_57
end Erdos151.Order67.ResidualAtlas
