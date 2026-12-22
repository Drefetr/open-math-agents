import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat139_0 : Array Nat := #[1081, 1585, 1129, 14945940729212621130748, 1177, 14510793916118954150508, 1225, 15221592957320308523220, 1081, 1585, 250, 250, 1177, 14675726995117058296572, 250, 250, 1081, 1585, 1129, 14824884235657288450884, 1305, 1842, 1353, 17453581155285448819068, 1081, 1585, 250, 250, 1305, 1842, 250, 59]
private theorem r139_0 : insertionInterval 7 (reps7[139]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat139_0 (by decide +kernel)
private def dat139_32 : Array Nat := #[1081, 1585, 1129, 14971881727498687972164, 1177, 1714, 1225, 17462228066572013437308, 1081, 1585, 250, 250, 1177, 1714, 250, 59, 1081, 1585, 1129, 17462259732506900759068, 1440, 1440, 1440, 59, 1081, 1585, 250, 59, 1440, 59, 59, 59]
private theorem r139_32 : insertionInterval 7 (reps7[139]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat139_32 (by decide +kernel)
private def dat139_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r139_64 : insertionInterval 7 (reps7[139]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat139_64 (by decide +kernel)
private def dat139_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r139_96 : insertionInterval 7 (reps7[139]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat139_96 (by decide +kernel)
private theorem p139 : familyInterval 7 reps7 reps8 139 140 := singleton_family (join_interval (join_interval r139_0 r139_32) (join_interval r139_64 r139_96))
theorem residual_extension_7_139 : familyInterval 7 reps7 reps8 139 140 := p139
#print axioms residual_extension_7_139
end Erdos151.Order67.ResidualAtlas
