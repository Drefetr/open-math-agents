import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat36_0 : Array Nat := #[1081, 1458, 1193, 14316588055809978739684, 1113, 1874, 14509092531276235277164, 14529810499133772956348, 1081, 1458, 1193, 14656767411336522109100, 1210, 1458, 14631202709907666731404, 15229129449819487633596, 1081, 1874, 1146, 1874, 1113, 1874, 1874, 1874, 1081, 250, 250, 250, 250, 250, 250, 59]
private theorem r36_0 : insertionInterval 7 (reps7[36]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat36_0 (by decide +kernel)
private def dat36_32 : Array Nat := #[1081, 1146, 1193, 442, 1113, 1146, 12712164724724525007196, 442, 1081, 1146, 1193, 442, 1376, 1376, 1376, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 250, 250, 59, 1376, 59, 59, 59]
private theorem r36_32 : insertionInterval 7 (reps7[36]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat36_32 (by decide +kernel)
private def dat36_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r36_64 : insertionInterval 7 (reps7[36]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat36_64 (by decide +kernel)
private def dat36_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r36_96 : insertionInterval 7 (reps7[36]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat36_96 (by decide +kernel)
private theorem p36 : familyInterval 7 reps7 reps8 36 37 := singleton_family (join_interval (join_interval r36_0 r36_32) (join_interval r36_64 r36_96))
theorem residual_extension_7_36 : familyInterval 7 reps7 reps8 36 37 := p36
#print axioms residual_extension_7_36
end Erdos151.Order67.ResidualAtlas
