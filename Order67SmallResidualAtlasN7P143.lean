import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat143_0 : Array Nat := #[1113, 1233, 1321, 14914310020485809349524, 1113, 1233, 1242, 1746, 1321, 7876906429694641513404, 1321, 8015703105236539415516, 1242, 490, 250, 250, 1113, 1626, 1321, 1834, 1113, 1626, 1626, 1626, 1321, 1834, 1321, 1834, 1626, 1626, 250, 59]
private theorem r143_0 : insertionInterval 7 (reps7[143]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat143_0 (by decide +kernel)
private def dat143_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r143_32 : insertionInterval 7 (reps7[143]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat143_32 (by decide +kernel)
private def dat143_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r143_64 : insertionInterval 7 (reps7[143]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat143_64 (by decide +kernel)
private def dat143_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r143_96 : insertionInterval 7 (reps7[143]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat143_96 (by decide +kernel)
private theorem p143 : familyInterval 7 reps7 reps8 143 144 := singleton_family (join_interval (join_interval r143_0 r143_32) (join_interval r143_64 r143_96))
theorem residual_extension_7_143 : familyInterval 7 reps7 reps8 143 144 := p143
#print axioms residual_extension_7_143
end Erdos151.Order67.ResidualAtlas
