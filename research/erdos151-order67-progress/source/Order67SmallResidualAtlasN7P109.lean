import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat109_0 : Array Nat := #[1081, 1329, 1225, 14317164375825171295396, 1177, 14465280730696992729700, 1225, 14474369382872345909852, 1081, 1329, 1338, 474, 1177, 14675726995117058295916, 378, 378, 1081, 1329, 10342395008854770486084, 10339663955557724889836, 442, 442, 442, 442, 1081, 1329, 1338, 474, 442, 442, 250, 59]
private theorem r109_0 : insertionInterval 7 (reps7[109]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat109_0 (by decide +kernel)
private def dat109_32 : Array Nat := #[1081, 1738, 1225, 1738, 1177, 1738, 1225, 1738, 1081, 14935197664430548063012, 474, 474, 1177, 1738, 378, 59, 1081, 1738, 1738, 1738, 442, 442, 442, 59, 1081, 14824949546647986639692, 1338, 59, 442, 59, 59, 59]
private theorem r109_32 : insertionInterval 7 (reps7[109]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat109_32 (by decide +kernel)
private def dat109_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_64 : insertionInterval 7 (reps7[109]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat109_64 (by decide +kernel)
private def dat109_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r109_96 : insertionInterval 7 (reps7[109]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat109_96 (by decide +kernel)
private theorem p109 : familyInterval 7 reps7 reps8 109 110 := singleton_family (join_interval (join_interval r109_0 r109_32) (join_interval r109_64 r109_96))
theorem residual_extension_7_109 : familyInterval 7 reps7 reps8 109 110 := p109
#print axioms residual_extension_7_109
end Erdos151.Order67.ResidualAtlas
