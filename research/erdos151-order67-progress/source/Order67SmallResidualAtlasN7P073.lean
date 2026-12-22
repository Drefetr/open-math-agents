import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat73_0 : Array Nat := #[1081, 1329, 1225, 1729, 1225, 1729, 1225, 1729, 1081, 1329, 1338, 14656674524044720212436, 1338, 14657250976000932579796, 1338, 12114545675339526473820, 1081, 1329, 1338, 14804212447837755148756, 1338, 14804788899793967516116, 1338, 12114547918343498795100, 1081, 1329, 1338, 14789283016168255326300, 1338, 14789285259171976972380, 250, 59]
private theorem r73_0 : insertionInterval 7 (reps7[73]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat73_0 (by decide +kernel)
private def dat73_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r73_32 : insertionInterval 7 (reps7[73]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat73_32 (by decide +kernel)
private def dat73_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r73_64 : insertionInterval 7 (reps7[73]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat73_64 (by decide +kernel)
private def dat73_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r73_96 : insertionInterval 7 (reps7[73]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat73_96 (by decide +kernel)
private theorem p73 : familyInterval 7 reps7 reps8 73 74 := singleton_family (join_interval (join_interval r73_0 r73_32) (join_interval r73_64 r73_96))
theorem residual_extension_7_73 : familyInterval 7 reps7 reps8 73 74 := p73
#print axioms residual_extension_7_73
end Erdos151.Order67.ResidualAtlas
