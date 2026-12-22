import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat12_0 : Array Nat := #[1081, 1714, 1193, 14363209680346777059380, 1113, 1874, 1353, 5674727358643234767844, 1081, 1714, 1193, 8036484668297132475364, 1210, 1714, 7434804459532348163076, 16993099352314649019332, 1081, 1874, 1353, 1874, 1113, 1874, 1353, 1874, 1081, 250, 250, 250, 250, 250, 250, 59]
private theorem r12_0 : insertionInterval 7 (reps7[12]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat12_0 (by decide +kernel)
private def dat12_32 : Array Nat := #[1081, 1714, 1193, 1714, 1113, 378, 378, 378, 1081, 1714, 1193, 1714, 378, 378, 378, 59, 1081, 1714, 1424, 1424, 1113, 378, 1424, 59, 1081, 250, 1424, 59, 250, 59, 59, 59]
private theorem r12_32 : insertionInterval 7 (reps7[12]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat12_32 (by decide +kernel)
private def dat12_64 : Array Nat := #[1081, 1146, 1193, 698, 1113, 1146, 1353, 698, 1081, 1146, 1193, 698, 1632, 1632, 1632, 59, 1081, 1146, 1353, 1146, 1113, 1146, 1353, 59, 1081, 250, 250, 59, 1632, 59, 59, 59]
private theorem r12_64 : insertionInterval 7 (reps7[12]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat12_64 (by decide +kernel)
private def dat12_96 : Array Nat := #[1081, 1146, 1193, 1146, 1113, 378, 378, 59, 1081, 1146, 1193, 59, 1632, 59, 59, 59, 1081, 1146, 1424, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r12_96 : insertionInterval 7 (reps7[12]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat12_96 (by decide +kernel)
private theorem p12 : familyInterval 7 reps7 reps8 12 13 := singleton_family (join_interval (join_interval r12_0 r12_32) (join_interval r12_64 r12_96))
theorem residual_extension_7_12 : familyInterval 7 reps7 reps8 12 13 := p12
#print axioms residual_extension_7_12
end Erdos151.Order67.ResidualAtlas
