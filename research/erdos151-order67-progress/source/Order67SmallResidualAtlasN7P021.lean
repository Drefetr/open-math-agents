import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat21_0 : Array Nat := #[1081, 14215634944355065705212, 14363208756207253916412, 14317092599701831887980, 1113, 14508516079320024752924, 14509092531276235277084, 14510924538650064652972, 1081, 14656087780109918937884, 14656664232066129462044, 14658498482443695229612, 1177, 14631166689906740698148, 14631202709907666732068, 17442738739180029903300, 1081, 14803625703902953873668, 14804202155859164397828, 14824877638587512885364, 1113, 14778740501759557900676, 14778776521760483934596, 14780059652927454251364, 1081, 14787963733058955778436, 14787999753059881812356, 14789283016168255326564, 1248, 1248, 1248, 59]
private theorem r21_0 : insertionInterval 7 (reps7[21]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat21_0 (by decide +kernel)
private def dat21_32 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1242, 1242, 378, 1081, 1210, 1210, 378, 1177, 1210, 1210, 59, 1081, 1146, 1146, 378, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r21_32 : insertionInterval 7 (reps7[21]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat21_32 (by decide +kernel)
private def dat21_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_64 : insertionInterval 7 (reps7[21]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat21_64 (by decide +kernel)
private def dat21_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_96 : insertionInterval 7 (reps7[21]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat21_96 (by decide +kernel)
private theorem p21 : familyInterval 7 reps7 reps8 21 22 := singleton_family (join_interval (join_interval r21_0 r21_32) (join_interval r21_64 r21_96))
theorem residual_extension_7_21 : familyInterval 7 reps7 reps8 21 22 := p21
#print axioms residual_extension_7_21
end Erdos151.Order67.ResidualAtlas
