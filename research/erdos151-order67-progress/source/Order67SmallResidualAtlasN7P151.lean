import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat151_0 : Array Nat := #[1081, 1473, 1473, 1473, 1561, 1473, 1473, 1473, 1081, 7972024564917096983220, 1594, 1506, 1561, 7436930167354707418036, 1594, 17442730162989199004204, 1081, 1594, 10342395008854770485940, 1506, 1561, 1594, 9798147176991271519156, 17451955637292789465644, 1081, 1594, 1594, 250, 1561, 1594, 1594, 59]
private theorem r151_0 : insertionInterval 7 (reps7[151]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat151_0 (by decide +kernel)
private def dat151_32 : Array Nat := #[1081, 1594, 1594, 1594, 1561, 12158143728726163069324, 12158753957679830499724, 17322796622076276933388, 1081, 1594, 1594, 378, 1561, 1594, 1594, 59, 1081, 1594, 1594, 442, 1561, 1594, 1594, 59, 1081, 1594, 1594, 59, 1561, 59, 59, 59]
private theorem r151_32 : insertionInterval 7 (reps7[151]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat151_32 (by decide +kernel)
private def dat151_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_64 : insertionInterval 7 (reps7[151]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat151_64 (by decide +kernel)
private def dat151_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_96 : insertionInterval 7 (reps7[151]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat151_96 (by decide +kernel)
private theorem p151 : familyInterval 7 reps7 reps8 151 152 := singleton_family (join_interval (join_interval r151_0 r151_32) (join_interval r151_64 r151_96))
theorem residual_extension_7_151 : familyInterval 7 reps7 reps8 151 152 := p151
#print axioms residual_extension_7_151
end Erdos151.Order67.ResidualAtlas
