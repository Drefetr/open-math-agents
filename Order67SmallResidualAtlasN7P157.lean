import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat157_0 : Array Nat := #[1081, 1329, 1129, 1377, 1177, 14925845657779566021812, 1225, 15248614555086812152420, 1081, 1329, 250, 250, 1177, 14677415844979602885516, 250, 250, 1081, 1329, 1129, 1377, 1561, 1842, 14807622078475449992292, 17453581155285448819092, 1081, 1329, 250, 250, 1561, 1842, 250, 59]
private theorem r157_0 : insertionInterval 7 (reps7[157]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat157_0 (by decide +kernel)
private def dat157_32 : Array Nat := #[1081, 442, 1129, 442, 1177, 442, 1225, 442, 1081, 442, 250, 250, 1177, 442, 250, 59, 1081, 442, 1129, 442, 1561, 442, 12896658907749078828164, 59, 1081, 442, 250, 59, 1561, 59, 59, 59]
private theorem r157_32 : insertionInterval 7 (reps7[157]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat157_32 (by decide +kernel)
private def dat157_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r157_64 : insertionInterval 7 (reps7[157]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat157_64 (by decide +kernel)
private def dat157_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r157_96 : insertionInterval 7 (reps7[157]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat157_96 (by decide +kernel)
private theorem p157 : familyInterval 7 reps7 reps8 157 158 := singleton_family (join_interval (join_interval r157_0 r157_32) (join_interval r157_64 r157_96))
theorem residual_extension_7_157 : familyInterval 7 reps7 reps8 157 158 := p157
#print axioms residual_extension_7_157
end Erdos151.Order67.ResidualAtlas
