import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat147_0 : Array Nat := #[1113, 1425, 1129, 14354558283052770071716, 1113, 1425, 1242, 1490, 1177, 1425, 1577, 14675150807043637117852, 1177, 1425, 14657346106296455201796, 17444360035048030241164, 1113, 10378025518783844129556, 1129, 10342541333511452920548, 1113, 1490, 250, 250, 1577, 14789285391113372337244, 1577, 17175830796167759332180, 1642, 17452534068369953948212, 250, 59]
private theorem r147_0 : insertionInterval 7 (reps7[147]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat147_0 (by decide +kernel)
private def dat147_32 : Array Nat := #[1113, 474, 1129, 474, 1113, 474, 1242, 378, 1177, 474, 1577, 474, 1177, 474, 1242, 59, 1113, 474, 1129, 474, 1113, 474, 250, 59, 1577, 474, 1577, 59, 1642, 59, 59, 59]
private theorem r147_32 : insertionInterval 7 (reps7[147]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat147_32 (by decide +kernel)
private def dat147_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_64 : insertionInterval 7 (reps7[147]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat147_64 (by decide +kernel)
private def dat147_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r147_96 : insertionInterval 7 (reps7[147]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat147_96 (by decide +kernel)
private theorem p147 : familyInterval 7 reps7 reps8 147 148 := singleton_family (join_interval (join_interval r147_0 r147_32) (join_interval r147_64 r147_96))
theorem residual_extension_7_147 : familyInterval 7 reps7 reps8 147 148 := p147
#print axioms residual_extension_7_147
end Erdos151.Order67.ResidualAtlas
