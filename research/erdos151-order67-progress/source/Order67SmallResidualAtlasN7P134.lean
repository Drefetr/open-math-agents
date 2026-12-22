import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat134_0 : Array Nat := #[1081, 1585, 1225, 1473, 1225, 1473, 1225, 1473, 1081, 1585, 1594, 14629097453546910651068, 1594, 7436355958398191147948, 1594, 14528577110963496521916, 1081, 1585, 1594, 14776671397341249016508, 1594, 9796962739081087818668, 1594, 14529153562920210239676, 1081, 1585, 1594, 474, 1594, 9946913608760880007756, 250, 59]
private theorem r134_0 : insertionInterval 7 (reps7[134]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat134_0 (by decide +kernel)
private def dat134_32 : Array Nat := #[1081, 1585, 1225, 14918309298318759068332, 1225, 1594, 1225, 15247432360184359518564, 1081, 1585, 1594, 1594, 1594, 1594, 378, 59, 1081, 1585, 1594, 1594, 1594, 1594, 442, 59, 1081, 1585, 1594, 59, 1594, 59, 59, 59]
private theorem r134_32 : insertionInterval 7 (reps7[134]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat134_32 (by decide +kernel)
private def dat134_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r134_64 : insertionInterval 7 (reps7[134]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat134_64 (by decide +kernel)
private def dat134_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r134_96 : insertionInterval 7 (reps7[134]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat134_96 (by decide +kernel)
private theorem p134 : familyInterval 7 reps7 reps8 134 135 := singleton_family (join_interval (join_interval r134_0 r134_32) (join_interval r134_64 r134_96))
theorem residual_extension_7_134 : familyInterval 7 reps7 reps8 134 135 := p134
#print axioms residual_extension_7_134
end Erdos151.Order67.ResidualAtlas
