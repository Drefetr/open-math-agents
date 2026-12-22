import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat15_0 : Array Nat := #[1129, 1137, 1129, 250, 1673, 5638506935993197171556, 1673, 250, 1673, 7990466805391180731236, 1673, 250, 1673, 7446909293070453342844, 1673, 250, 1129, 1137, 1129, 250, 1801, 1394, 1801, 250, 1801, 1394, 1801, 250, 1801, 1394, 1801, 59]
private theorem r15_0 : insertionInterval 7 (reps7[15]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat15_0 (by decide +kernel)
private def dat15_32 : Array Nat := #[1129, 1137, 1129, 250, 1673, 1266, 1673, 250, 1673, 1266, 1673, 250, 1673, 1266, 1673, 59, 1129, 1137, 1129, 250, 1440, 1440, 1440, 59, 1472, 1472, 1472, 59, 1440, 59, 59, 59]
private theorem r15_32 : insertionInterval 7 (reps7[15]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat15_32 (by decide +kernel)
private def dat15_64 : Array Nat := #[1129, 1137, 1129, 250, 1258, 1266, 1258, 250, 1258, 1266, 1258, 250, 746, 746, 746, 59, 1129, 1137, 1129, 250, 1386, 1394, 1386, 59, 1386, 1394, 1386, 59, 746, 59, 59, 59]
private theorem r15_64 : insertionInterval 7 (reps7[15]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat15_64 (by decide +kernel)
private def dat15_96 : Array Nat := #[1129, 1137, 1129, 250, 1258, 1266, 1258, 59, 1258, 1266, 1258, 59, 746, 59, 59, 59, 1129, 1137, 1129, 59, 1440, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r15_96 : insertionInterval 7 (reps7[15]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat15_96 (by decide +kernel)
private theorem p15 : familyInterval 7 reps7 reps8 15 16 := singleton_family (join_interval (join_interval r15_0 r15_32) (join_interval r15_64 r15_96))
theorem residual_extension_7_15 : familyInterval 7 reps7 reps8 15 16 := p15
#print axioms residual_extension_7_15
end Erdos151.Order67.ResidualAtlas
