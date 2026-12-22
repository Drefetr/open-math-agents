import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat24_0 : Array Nat := #[1081, 14943666453182259202356, 1193, 14363209680346777060060, 1113, 14502066915855658222284, 1353, 14475661749935127298988, 1081, 14658285527932117025484, 1193, 14623269338786573222828, 1210, 14632492570085941609412, 14343686575957580383356, 17424763043477555151436, 1081, 14804776364811655119116, 1353, 14770737597520843276684, 1113, 14780060048751648637260, 1353, 15238211239941278630124, 1081, 250, 250, 250, 250, 250, 250, 59]
private theorem r24_0 : insertionInterval 7 (reps7[24]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat24_0 (by decide +kernel)
private def dat24_32 : Array Nat := #[1081, 14943667377321782345996, 1193, 14918345186378305405324, 1113, 378, 378, 378, 1081, 14936821203849743761740, 1193, 15248008680199198179564, 378, 378, 378, 59, 1081, 14946010658152157053060, 1424, 1424, 1113, 378, 1424, 59, 1081, 250, 1424, 59, 250, 59, 59, 59]
private theorem r24_32 : insertionInterval 7 (reps7[24]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat24_32 (by decide +kernel)
private def dat24_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r24_64 : insertionInterval 7 (reps7[24]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat24_64 (by decide +kernel)
private def dat24_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r24_96 : insertionInterval 7 (reps7[24]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat24_96 (by decide +kernel)
private theorem p24 : familyInterval 7 reps7 reps8 24 25 := singleton_family (join_interval (join_interval r24_0 r24_32) (join_interval r24_64 r24_96))
theorem residual_extension_7_24 : familyInterval 7 reps7 reps8 24 25 := p24
#print axioms residual_extension_7_24
end Erdos151.Order67.ResidualAtlas
