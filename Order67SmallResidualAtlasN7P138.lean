import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat138_0 : Array Nat := #[1081, 1585, 1417, 1954, 1113, 12452829030331575175764, 1417, 14943139612290197783572, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r138_0 : insertionInterval 7 (reps7[138]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat138_0 (by decide +kernel)
private def dat138_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r138_32 : insertionInterval 7 (reps7[138]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat138_32 (by decide +kernel)
private def dat138_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r138_64 : insertionInterval 7 (reps7[138]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat138_64 (by decide +kernel)
private def dat138_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r138_96 : insertionInterval 7 (reps7[138]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat138_96 (by decide +kernel)
private theorem p138 : familyInterval 7 reps7 reps8 138 139 := singleton_family (join_interval (join_interval r138_0 r138_32) (join_interval r138_64 r138_96))
theorem residual_extension_7_138 : familyInterval 7 reps7 reps8 138 139 := p138
#print axioms residual_extension_7_138
end Erdos151.Order67.ResidualAtlas
