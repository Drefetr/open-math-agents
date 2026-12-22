import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat32_0 : Array Nat := #[1081, 1650, 1193, 1954, 1113, 1874, 12710534984059488698684, 17462261843569226579996, 1081, 1458, 1193, 1954, 1210, 1458, 1954, 1954, 1081, 1650, 1146, 1650, 1113, 1874, 1874, 1874, 1081, 250, 250, 250, 250, 250, 250, 59]
private theorem r32_0 : insertionInterval 7 (reps7[32]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat32_0 (by decide +kernel)
private def dat32_32 : Array Nat := #[1081, 1146, 1193, 442, 1113, 1146, 12728918115338476453996, 442, 1081, 1146, 1193, 442, 1376, 1376, 1376, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 250, 250, 59, 1376, 59, 59, 59]
private theorem r32_32 : insertionInterval 7 (reps7[32]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat32_32 (by decide +kernel)
private def dat32_64 : Array Nat := #[1081, 634, 1193, 634, 1113, 634, 14933844604871250116716, 634, 1081, 634, 1193, 634, 1210, 634, 1210, 59, 1081, 634, 1680, 1680, 1113, 634, 1680, 59, 1081, 250, 1680, 59, 250, 59, 59, 59]
private theorem r32_64 : insertionInterval 7 (reps7[32]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat32_64 (by decide +kernel)
private def dat32_96 : Array Nat := #[1081, 634, 1193, 634, 1113, 634, 1146, 59, 1081, 634, 1193, 59, 1376, 59, 59, 59, 1081, 634, 1680, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r32_96 : insertionInterval 7 (reps7[32]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat32_96 (by decide +kernel)
private theorem p32 : familyInterval 7 reps7 reps8 32 33 := singleton_family (join_interval (join_interval r32_0 r32_32) (join_interval r32_64 r32_96))
theorem residual_extension_7_32 : familyInterval 7 reps7 reps8 32 33 := p32
#print axioms residual_extension_7_32
end Erdos151.Order67.ResidualAtlas
