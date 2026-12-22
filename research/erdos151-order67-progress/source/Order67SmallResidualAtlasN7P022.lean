import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat22_0 : Array Nat := #[1146, 1394, 1386, 1386, 1242, 1746, 1738, 1738, 1210, 1714, 1706, 1706, 1210, 1714, 1706, 1706, 1146, 1394, 1386, 1386, 1146, 1394, 1386, 1386, 1146, 1394, 1386, 1386, 1248, 1248, 1248, 59]
private theorem r22_0 : insertionInterval 7 (reps7[22]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat22_0 (by decide +kernel)
private def dat22_32 : Array Nat := #[1146, 1146, 1146, 1304, 1242, 1242, 1242, 1304, 1210, 1210, 1210, 1304, 1210, 1210, 1210, 59, 1146, 1146, 1146, 1304, 1146, 1146, 1146, 59, 1146, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r22_32 : insertionInterval 7 (reps7[22]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat22_32 (by decide +kernel)
private def dat22_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r22_64 : insertionInterval 7 (reps7[22]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat22_64 (by decide +kernel)
private def dat22_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r22_96 : insertionInterval 7 (reps7[22]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat22_96 (by decide +kernel)
private theorem p22 : familyInterval 7 reps7 reps8 22 23 := singleton_family (join_interval (join_interval r22_0 r22_32) (join_interval r22_64 r22_96))
theorem residual_extension_7_22 : familyInterval 7 reps7 reps8 22 23 := p22
#print axioms residual_extension_7_22
end Erdos151.Order67.ResidualAtlas
