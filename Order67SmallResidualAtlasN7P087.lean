import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat87_0 : Array Nat := #[1129, 1137, 1129, 378, 1353, 1361, 1353, 378, 1193, 1201, 1193, 378, 1673, 1681, 1673, 378, 1129, 1137, 1129, 378, 1353, 1361, 1353, 378, 1386, 1394, 1386, 250, 17462261843569226580212, 17462261711627831216436, 17462261843569226580276, 59]
private theorem r87_0 : insertionInterval 7 (reps7[87]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat87_0 (by decide +kernel)
private def dat87_32 : Array Nat := #[1129, 1137, 1129, 378, 1673, 1681, 1673, 378, 1193, 1201, 1193, 378, 1673, 1681, 1673, 59, 1129, 1137, 1129, 378, 1706, 1714, 1706, 59, 490, 490, 490, 59, 490, 59, 59, 59]
private theorem r87_32 : insertionInterval 7 (reps7[87]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat87_32 (by decide +kernel)
private def dat87_64 : Array Nat := #[1129, 1137, 1129, 378, 1353, 1361, 1353, 378, 1193, 1201, 1193, 378, 1386, 1394, 1386, 59, 1129, 1137, 1129, 378, 1353, 1361, 1353, 59, 746, 746, 746, 59, 746, 59, 59, 59]
private theorem r87_64 : insertionInterval 7 (reps7[87]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat87_64 (by decide +kernel)
private def dat87_96 : Array Nat := #[1129, 1137, 1129, 378, 1824, 1824, 1824, 59, 1193, 1201, 1193, 59, 1824, 59, 59, 59, 1129, 1137, 1129, 59, 1824, 59, 59, 59, 490, 59, 59, 59, 59, 59, 59, 59]
private theorem r87_96 : insertionInterval 7 (reps7[87]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat87_96 (by decide +kernel)
private theorem p87 : familyInterval 7 reps7 reps8 87 88 := singleton_family (join_interval (join_interval r87_0 r87_32) (join_interval r87_64 r87_96))
theorem residual_extension_7_87 : familyInterval 7 reps7 reps8 87 88 := p87
#print axioms residual_extension_7_87
end Erdos151.Order67.ResidualAtlas
