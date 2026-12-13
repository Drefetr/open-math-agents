import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat105_0 : Array Nat := #[1113, 1617, 1129, 1633, 1113, 1617, 250, 250, 1177, 14658496503322765693436, 1193, 17462259468624109570116, 1177, 17462261711627831216196, 250, 250, 1113, 1617, 1129, 1633, 1113, 1617, 250, 250, 1305, 1874, 1321, 1890, 1305, 1874, 250, 59]
private theorem r105_0 : insertionInterval 7 (reps7[105]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat105_0 (by decide +kernel)
private def dat105_32 : Array Nat := #[1113, 1617, 1129, 1633, 1113, 1617, 250, 250, 1177, 1746, 1193, 1762, 1177, 1746, 250, 59, 1113, 1617, 1129, 1633, 1113, 1617, 250, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r105_32 : insertionInterval 7 (reps7[105]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat105_32 (by decide +kernel)
private def dat105_64 : Array Nat := #[1113, 730, 1129, 730, 1113, 730, 250, 250, 1177, 730, 1193, 730, 1177, 730, 250, 59, 1113, 730, 1129, 730, 1113, 730, 250, 59, 1305, 730, 1321, 59, 1305, 59, 59, 59]
private theorem r105_64 : insertionInterval 7 (reps7[105]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat105_64 (by decide +kernel)
private def dat105_96 : Array Nat := #[1113, 730, 1129, 730, 1113, 730, 250, 59, 1177, 730, 1193, 59, 1177, 59, 59, 59, 1113, 1920, 1129, 59, 1113, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r105_96 : insertionInterval 7 (reps7[105]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat105_96 (by decide +kernel)
private theorem p105 : familyInterval 7 reps7 reps8 105 106 := singleton_family (join_interval (join_interval r105_0 r105_32) (join_interval r105_64 r105_96))
theorem residual_extension_7_105 : familyInterval 7 reps7 reps8 105 106 := p105
#print axioms residual_extension_7_105
end Erdos151.Order67.ResidualAtlas
