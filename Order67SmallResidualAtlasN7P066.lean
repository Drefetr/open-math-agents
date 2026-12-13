import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat66_0 : Array Nat := #[1081, 1697, 1697, 1697, 1113, 1729, 1729, 1729, 1081, 1697, 1697, 1697, 1305, 14196186520442613281420, 14343760464236196856460, 16678852419886205054060, 1081, 1146, 1146, 250, 1113, 1370, 1370, 250, 1081, 1338, 1338, 250, 1305, 1338, 1338, 59]
private theorem r66_0 : insertionInterval 7 (reps7[66]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat66_0 (by decide +kernel)
private def dat66_32 : Array Nat := #[1081, 1697, 1697, 1697, 1113, 1729, 1729, 1729, 1081, 1697, 1697, 1697, 1376, 1376, 1376, 59, 1081, 1146, 1146, 250, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1376, 59, 59, 59]
private theorem r66_32 : insertionInterval 7 (reps7[66]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat66_32 (by decide +kernel)
private def dat66_64 : Array Nat := #[1081, 1146, 1146, 634, 1113, 1370, 1370, 634, 1081, 1338, 1338, 634, 1305, 1338, 1338, 59, 1081, 1146, 1146, 250, 1113, 1370, 1370, 59, 1081, 1338, 1338, 59, 1305, 59, 59, 59]
private theorem r66_64 : insertionInterval 7 (reps7[66]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat66_64 (by decide +kernel)
private def dat66_96 : Array Nat := #[1081, 1146, 1146, 634, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1376, 59, 59, 59, 1081, 1146, 1146, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r66_96 : insertionInterval 7 (reps7[66]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat66_96 (by decide +kernel)
private theorem p66 : familyInterval 7 reps7 reps8 66 67 := singleton_family (join_interval (join_interval r66_0 r66_32) (join_interval r66_64 r66_96))
theorem residual_extension_7_66 : familyInterval 7 reps7 reps8 66 67 := p66
#print axioms residual_extension_7_66
end Erdos151.Order67.ResidualAtlas
