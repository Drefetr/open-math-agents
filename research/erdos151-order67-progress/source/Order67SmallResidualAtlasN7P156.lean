import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat156_0 : Array Nat := #[1081, 1329, 1193, 1506, 1113, 1361, 1225, 14529839658182250662748, 1081, 1329, 1193, 14677413601975881239388, 1561, 1842, 1706, 17462261843569226580108, 1081, 1329, 250, 250, 1113, 1361, 250, 250, 1081, 1329, 250, 250, 1561, 1842, 250, 59]
private theorem r156_0 : insertionInterval 7 (reps7[156]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat156_0 (by decide +kernel)
private def dat156_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 378, 1081, 378, 1193, 378, 1561, 378, 1706, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 1561, 59, 59, 59]
private theorem r156_32 : insertionInterval 7 (reps7[156]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat156_32 (by decide +kernel)
private def dat156_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r156_64 : insertionInterval 7 (reps7[156]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat156_64 (by decide +kernel)
private def dat156_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r156_96 : insertionInterval 7 (reps7[156]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat156_96 (by decide +kernel)
private theorem p156 : familyInterval 7 reps7 reps8 156 157 := singleton_family (join_interval (join_interval r156_0 r156_32) (join_interval r156_64 r156_96))
theorem residual_extension_7_156 : familyInterval 7 reps7 reps8 156 157 := p156
#print axioms residual_extension_7_156
end Erdos151.Order67.ResidualAtlas
