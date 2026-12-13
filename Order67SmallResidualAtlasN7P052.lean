import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat52_0 : Array Nat := #[1129, 1137, 1129, 250, 1801, 1809, 1801, 250, 1193, 1201, 1193, 250, 1801, 1809, 1801, 250, 1129, 1137, 1129, 250, 1801, 1809, 1801, 250, 1801, 1809, 1801, 250, 1801, 1809, 1801, 59]
private theorem r52_0 : insertionInterval 7 (reps7[52]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat52_0 (by decide +kernel)
private def dat52_32 : Array Nat := #[1129, 1137, 1129, 250, 1258, 1266, 1258, 250, 1193, 1201, 1193, 250, 1258, 1266, 1258, 59, 1129, 1137, 1129, 250, 1258, 1266, 1258, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r52_32 : insertionInterval 7 (reps7[52]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat52_32 (by decide +kernel)
private def dat52_64 : Array Nat := #[1129, 1137, 1129, 250, 1258, 1266, 1258, 250, 1193, 1201, 1193, 250, 1258, 1266, 1258, 59, 1129, 1137, 1129, 250, 1258, 1266, 1258, 59, 1728, 1728, 1728, 59, 1728, 59, 59, 59]
private theorem r52_64 : insertionInterval 7 (reps7[52]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat52_64 (by decide +kernel)
private def dat52_96 : Array Nat := #[1129, 1137, 1129, 250, 1258, 874, 1258, 59, 1193, 1201, 1193, 59, 1258, 59, 59, 59, 1129, 1137, 1129, 59, 1258, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r52_96 : insertionInterval 7 (reps7[52]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat52_96 (by decide +kernel)
private theorem p52 : familyInterval 7 reps7 reps8 52 53 := singleton_family (join_interval (join_interval r52_0 r52_32) (join_interval r52_64 r52_96))
theorem residual_extension_7_52 : familyInterval 7 reps7 reps8 52 53 := p52
#print axioms residual_extension_7_52
end Erdos151.Order67.ResidualAtlas
