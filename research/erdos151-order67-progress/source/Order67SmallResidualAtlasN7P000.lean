import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[1081, 1825, 1825, 1825, 1113, 1857, 1857, 1857, 1081, 1825, 1825, 1825, 1177, 1921, 1921, 1921, 1081, 1825, 1825, 1825, 1113, 1857, 1857, 1857, 1081, 1825, 1825, 1825, 1248, 1248, 1248, 59]
private theorem r0_0 : insertionInterval 7 (reps7[0]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat0_0 (by decide +kernel)
private def dat0_32 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1242, 1242, 378, 1081, 1210, 1210, 378, 1177, 1210, 1210, 59, 1081, 1146, 1146, 378, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r0_32 : insertionInterval 7 (reps7[0]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat0_32 (by decide +kernel)
private def dat0_64 : Array Nat := #[1081, 1146, 1146, 634, 1113, 1242, 1242, 634, 1081, 1210, 1210, 634, 1177, 1210, 1210, 59, 1081, 1146, 1146, 634, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r0_64 : insertionInterval 7 (reps7[0]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat0_64 (by decide +kernel)
private def dat0_96 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1242, 1242, 59, 1081, 1210, 1210, 59, 1177, 59, 59, 59, 1081, 1146, 1146, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r0_96 : insertionInterval 7 (reps7[0]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat0_96 (by decide +kernel)
private theorem p0 : familyInterval 7 reps7 reps8 0 1 := singleton_family (join_interval (join_interval r0_0 r0_32) (join_interval r0_64 r0_96))
theorem residual_extension_7_0 : familyInterval 7 reps7 reps8 0 1 := p0
#print axioms residual_extension_7_0
end Erdos151.Order67.ResidualAtlas
