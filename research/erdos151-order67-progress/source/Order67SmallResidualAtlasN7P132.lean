import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat132_0 : Array Nat := #[1081, 1201, 1609, 1762, 1305, 14510238706177510741060, 1609, 12160586361427341673556, 1081, 1201, 1338, 1458, 1305, 1458, 1338, 1458, 1081, 442, 1609, 442, 1305, 442, 1609, 442, 1081, 442, 1338, 250, 1305, 442, 1338, 59]
private theorem r132_0 : insertionInterval 7 (reps7[132]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat132_0 (by decide +kernel)
private def dat132_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_32 : insertionInterval 7 (reps7[132]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat132_32 (by decide +kernel)
private def dat132_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r132_64 : insertionInterval 7 (reps7[132]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat132_64 (by decide +kernel)
private def dat132_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_96 : insertionInterval 7 (reps7[132]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat132_96 (by decide +kernel)
private theorem p132 : familyInterval 7 reps7 reps8 132 133 := singleton_family (join_interval (join_interval r132_0 r132_32) (join_interval r132_64 r132_96))
theorem residual_extension_7_132 : familyInterval 7 reps7 reps8 132 133 := p132
#print axioms residual_extension_7_132
end Erdos151.Order67.ResidualAtlas
