import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat72_0 : Array Nat := #[1081, 1329, 1193, 1729, 1113, 1729, 1225, 1729, 1081, 1329, 1193, 14933468572444304479020, 1338, 14971334830414647268044, 1738, 12894929419938515519820, 1081, 1329, 1338, 14971875130428912407244, 1113, 14943268255700386583340, 1738, 12895472094897772792140, 1081, 1329, 1338, 15248109747308157012300, 1338, 15248652422267288947020, 250, 59]
private theorem r72_0 : insertionInterval 7 (reps7[72]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat72_0 (by decide +kernel)
private def dat72_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r72_32 : insertionInterval 7 (reps7[72]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat72_32 (by decide +kernel)
private def dat72_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r72_64 : insertionInterval 7 (reps7[72]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat72_64 (by decide +kernel)
private def dat72_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r72_96 : insertionInterval 7 (reps7[72]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat72_96 (by decide +kernel)
private theorem p72 : familyInterval 7 reps7 reps8 72 73 := singleton_family (join_interval (join_interval r72_0 r72_32) (join_interval r72_64 r72_96))
theorem residual_extension_7_72 : familyInterval 7 reps7 reps8 72 73 := p72
#print axioms residual_extension_7_72
end Erdos151.Order67.ResidualAtlas
