import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat43_0 : Array Nat := #[1113, 1825, 1825, 1825, 1113, 1242, 1242, 250, 1177, 1825, 1825, 1825, 1177, 1954, 1954, 250, 1113, 1825, 1825, 1825, 1113, 1890, 1890, 250, 1825, 1825, 1825, 1825, 9909556380661514273668, 1890, 1890, 59]
private theorem r43_0 : insertionInterval 7 (reps7[43]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat43_0 (by decide +kernel)
private def dat43_32 : Array Nat := #[1113, 11863675074892673364180, 1242, 1890, 1113, 1242, 1242, 250, 1177, 1954, 1242, 1954, 1177, 1242, 1242, 59, 1113, 1890, 1242, 1890, 1113, 1242, 1242, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r43_32 : insertionInterval 7 (reps7[43]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat43_32 (by decide +kernel)
private def dat43_64 : Array Nat := #[1113, 1242, 14363208756207253915860, 1890, 1113, 1242, 1242, 250, 1177, 1242, 1954, 1954, 1177, 1242, 1242, 59, 1113, 1242, 1890, 1890, 1113, 1242, 1242, 59, 1728, 1728, 1728, 59, 1728, 59, 59, 59]
private theorem r43_64 : insertionInterval 7 (reps7[43]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat43_64 (by decide +kernel)
private def dat43_96 : Array Nat := #[1113, 1242, 1242, 1242, 1113, 1242, 1242, 59, 1177, 1242, 1242, 59, 1177, 59, 59, 59, 1113, 1242, 1242, 59, 1113, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r43_96 : insertionInterval 7 (reps7[43]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat43_96 (by decide +kernel)
private theorem p43 : familyInterval 7 reps7 reps8 43 44 := singleton_family (join_interval (join_interval r43_0 r43_32) (join_interval r43_64 r43_96))
theorem residual_extension_7_43 : familyInterval 7 reps7 reps8 43 44 := p43
#print axioms residual_extension_7_43
end Erdos151.Order67.ResidualAtlas
