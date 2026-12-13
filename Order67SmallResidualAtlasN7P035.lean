import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat35_0 : Array Nat := #[1081, 1137, 1321, 14804104783659146550020, 1177, 1233, 1801, 17323873263862320529452, 1081, 250, 1321, 250, 1177, 250, 1801, 250, 1081, 1137, 1321, 10397665394049979354228, 1801, 10242050677162177467556, 1801, 17168195083706951631596, 1081, 250, 1321, 250, 1801, 250, 1801, 59]
private theorem r35_0 : insertionInterval 7 (reps7[35]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat35_0 (by decide +kernel)
private def dat35_32 : Array Nat := #[1081, 1137, 1210, 1266, 1177, 1233, 12713887352681237414196, 17323873263862320530124, 1081, 250, 1210, 250, 1177, 250, 17297430097140776993796, 59, 1081, 1137, 442, 442, 1834, 12879358620017370862524, 442, 59, 1081, 250, 442, 59, 1834, 59, 59, 59]
private theorem r35_32 : insertionInterval 7 (reps7[35]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat35_32 (by decide +kernel)
private def dat35_64 : Array Nat := #[1081, 1137, 1321, 1266, 1177, 1233, 1210, 1266, 1081, 250, 1321, 250, 1177, 250, 1210, 59, 1081, 1137, 1321, 1266, 1696, 1696, 1696, 59, 1081, 250, 1321, 59, 1696, 59, 59, 59]
private theorem r35_64 : insertionInterval 7 (reps7[35]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat35_64 (by decide +kernel)
private def dat35_96 : Array Nat := #[1081, 1137, 1210, 826, 1177, 1233, 1210, 59, 1081, 250, 1210, 59, 1177, 59, 59, 59, 1081, 1137, 442, 59, 1696, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r35_96 : insertionInterval 7 (reps7[35]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat35_96 (by decide +kernel)
private theorem p35 : familyInterval 7 reps7 reps8 35 36 := singleton_family (join_interval (join_interval r35_0 r35_32) (join_interval r35_64 r35_96))
theorem residual_extension_7_35 : familyInterval 7 reps7 reps8 35 36 := p35
#print axioms residual_extension_7_35
end Erdos151.Order67.ResidualAtlas
