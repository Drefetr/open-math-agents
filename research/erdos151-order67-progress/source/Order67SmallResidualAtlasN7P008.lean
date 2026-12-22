import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat8_0 : Array Nat := #[1081, 1825, 1825, 1825, 1113, 5654078923905080762428, 5654655375861291286588, 2399894821571858771980, 1081, 1825, 1825, 1825, 1177, 7878165416137910653532, 7878167659141631378012, 17019645697143083174572, 1081, 1825, 1825, 1825, 1113, 10377699097421033771612, 10377701340424754496092, 17175830532284968143532, 1081, 1825, 1825, 1825, 1248, 1248, 1248, 59]
private theorem r8_0 : insertionInterval 7 (reps7[8]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat8_0 (by decide +kernel)
private def dat8_32 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1242, 1242, 378, 1081, 1210, 1210, 378, 1177, 1210, 1210, 59, 1081, 1146, 1146, 378, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r8_32 : insertionInterval 7 (reps7[8]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat8_32 (by decide +kernel)
private def dat8_64 : Array Nat := #[1081, 1146, 1146, 1146, 1113, 1242, 1242, 698, 1081, 1146, 1146, 634, 1177, 1210, 1210, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r8_64 : insertionInterval 7 (reps7[8]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat8_64 (by decide +kernel)
private def dat8_96 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1242, 1242, 59, 1081, 1146, 1146, 59, 1177, 59, 59, 59, 1081, 1146, 1146, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r8_96 : insertionInterval 7 (reps7[8]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat8_96 (by decide +kernel)
private theorem p8 : familyInterval 7 reps7 reps8 8 9 := singleton_family (join_interval (join_interval r8_0 r8_32) (join_interval r8_64 r8_96))
theorem residual_extension_7_8 : familyInterval 7 reps7 reps8 8 9 := p8
#print axioms residual_extension_7_8
end Erdos151.Order67.ResidualAtlas
