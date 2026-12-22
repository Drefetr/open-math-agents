import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat130_0 : Array Nat := #[1081, 1201, 1609, 14317706918844802214780, 1609, 14465280730696992729980, 1609, 14471660889357178545260, 1081, 1201, 1210, 1458, 1210, 1458, 250, 250, 1081, 1329, 1609, 1866, 1609, 1866, 1609, 1866, 1081, 1329, 1338, 1338, 1338, 1338, 250, 59]
private theorem r130_0 : insertionInterval 7 (reps7[130]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat130_0 (by decide +kernel)
private def dat130_32 : Array Nat := #[1081, 1201, 1609, 1738, 1609, 1738, 1609, 1738, 1081, 1201, 1210, 1210, 1210, 1210, 250, 59, 1081, 1416, 1609, 1416, 1609, 1416, 1609, 59, 1081, 1416, 1210, 59, 1210, 59, 59, 59]
private theorem r130_32 : insertionInterval 7 (reps7[130]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat130_32 (by decide +kernel)
private def dat130_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r130_64 : insertionInterval 7 (reps7[130]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat130_64 (by decide +kernel)
private def dat130_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r130_96 : insertionInterval 7 (reps7[130]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat130_96 (by decide +kernel)
private theorem p130 : familyInterval 7 reps7 reps8 130 131 := singleton_family (join_interval (join_interval r130_0 r130_32) (join_interval r130_64 r130_96))
theorem residual_extension_7_130 : familyInterval 7 reps7 reps8 130 131 := p130
#print axioms residual_extension_7_130
end Erdos151.Order67.ResidualAtlas
