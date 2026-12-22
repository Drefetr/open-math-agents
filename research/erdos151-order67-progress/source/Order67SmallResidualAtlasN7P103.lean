import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat103_0 : Array Nat := #[1081, 1585, 1193, 14970222432510584947332, 1113, 1617, 1225, 17461142980536651808932, 1081, 1585, 1193, 17461719300551490470052, 1305, 15229129317878092269636, 1417, 17461653857619272040660, 1081, 1585, 250, 250, 1113, 1617, 250, 250, 1081, 1585, 250, 250, 1305, 17176913639201397803772, 250, 59]
private theorem r103_0 : insertionInterval 7 (reps7[103]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat103_0 (by decide +kernel)
private def dat103_32 : Array Nat := #[1081, 1585, 1193, 12896623019689547236332, 1113, 1617, 1225, 17322792399951617917764, 1081, 1585, 1193, 17323368719966456578884, 1376, 1376, 1376, 59, 1081, 1585, 250, 250, 1113, 1617, 250, 59, 1081, 1585, 250, 59, 1376, 59, 59, 59]
private theorem r103_32 : insertionInterval 7 (reps7[103]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat103_32 (by decide +kernel)
private def dat103_64 : Array Nat := #[1081, 634, 1193, 634, 1113, 634, 1225, 634, 1081, 634, 1193, 634, 1305, 634, 1417, 59, 1081, 634, 250, 250, 1113, 634, 250, 59, 1081, 634, 250, 59, 1305, 59, 59, 59]
private theorem r103_64 : insertionInterval 7 (reps7[103]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat103_64 (by decide +kernel)
private def dat103_96 : Array Nat := #[1081, 634, 1193, 634, 1113, 634, 1225, 59, 1081, 634, 1193, 59, 1376, 59, 59, 59, 1081, 634, 250, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r103_96 : insertionInterval 7 (reps7[103]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat103_96 (by decide +kernel)
private theorem p103 : familyInterval 7 reps7 reps8 103 104 := singleton_family (join_interval (join_interval r103_0 r103_32) (join_interval r103_64 r103_96))
theorem residual_extension_7_103 : familyInterval 7 reps7 reps8 103 104 := p103
#print axioms residual_extension_7_103
end Erdos151.Order67.ResidualAtlas
