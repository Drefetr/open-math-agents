import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat60_0 : Array Nat := #[1113, 1137, 1801, 14363205194339334689636, 1113, 250, 1801, 250, 1177, 1201, 1801, 14677312270984131218156, 1177, 250, 1801, 250, 1113, 1137, 1801, 14824883971774497262316, 1113, 250, 1801, 250, 1801, 14788200172589148541900, 1801, 17452531957307628126732, 1801, 250, 1801, 59]
private theorem r60_0 : insertionInterval 7 (reps7[60]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat60_0 (by decide +kernel)
private def dat60_32 : Array Nat := #[1113, 1137, 1242, 1266, 1113, 250, 1242, 250, 1177, 1201, 1242, 1266, 1177, 250, 1242, 59, 1113, 1137, 1242, 1266, 1113, 250, 1242, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r60_32 : insertionInterval 7 (reps7[60]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat60_32 (by decide +kernel)
private def dat60_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r60_64 : insertionInterval 7 (reps7[60]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat60_64 (by decide +kernel)
private def dat60_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r60_96 : insertionInterval 7 (reps7[60]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat60_96 (by decide +kernel)
private theorem p60 : familyInterval 7 reps7 reps8 60 61 := singleton_family (join_interval (join_interval r60_0 r60_32) (join_interval r60_64 r60_96))
theorem residual_extension_7_60 : familyInterval 7 reps7 reps8 60 61 := p60
#print axioms residual_extension_7_60
end Erdos151.Order67.ResidualAtlas
