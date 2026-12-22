import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat133_0 : Array Nat := #[1113, 1361, 1129, 1377, 1113, 1361, 250, 250, 1177, 1425, 1193, 1441, 1177, 1425, 250, 250, 1113, 1361, 1129, 1377, 1113, 1361, 250, 250, 1561, 17452529714303907402236, 1577, 17452396585433868372588, 1561, 17452432605434795788908, 250, 59]
private theorem r133_0 : insertionInterval 7 (reps7[133]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat133_0 (by decide +kernel)
private def dat133_32 : Array Nat := #[1113, 474, 1129, 474, 1113, 474, 250, 250, 1177, 474, 1193, 474, 1177, 474, 250, 59, 1113, 474, 1129, 474, 1113, 474, 250, 59, 1561, 474, 1577, 59, 1561, 59, 59, 59]
private theorem r133_32 : insertionInterval 7 (reps7[133]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat133_32 (by decide +kernel)
private def dat133_64 : Array Nat := #[1113, 1361, 1129, 1377, 1113, 1361, 250, 250, 1177, 1425, 1193, 1441, 1177, 1425, 250, 59, 1113, 1361, 1129, 1377, 1113, 1361, 250, 59, 1728, 1728, 1728, 59, 1728, 59, 59, 59]
private theorem r133_64 : insertionInterval 7 (reps7[133]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat133_64 (by decide +kernel)
private def dat133_96 : Array Nat := #[1113, 474, 1129, 474, 1113, 474, 250, 59, 1177, 474, 1193, 59, 1177, 59, 59, 59, 1113, 474, 1129, 59, 1113, 59, 59, 59, 1728, 59, 59, 59, 59, 59, 59, 59]
private theorem r133_96 : insertionInterval 7 (reps7[133]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat133_96 (by decide +kernel)
private theorem p133 : familyInterval 7 reps7 reps8 133 134 := singleton_family (join_interval (join_interval r133_0 r133_32) (join_interval r133_64 r133_96))
theorem residual_extension_7_133 : familyInterval 7 reps7 reps8 133 134 := p133
#print axioms residual_extension_7_133
end Erdos151.Order67.ResidualAtlas
