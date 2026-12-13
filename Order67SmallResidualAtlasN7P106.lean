import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat106_0 : Array Nat := #[1081, 1233, 1321, 9650638544188383367604, 1177, 1233, 4928314827922470535236, 16881799924435205030540, 1081, 1338, 1321, 474, 1177, 378, 1834, 378, 1081, 10378038977905679670268, 1321, 10490619690837795310436, 442, 442, 442, 442, 1081, 1338, 1321, 474, 442, 250, 442, 59]
private theorem r106_0 : insertionInterval 7 (reps7[106]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat106_0 (by decide +kernel)
private def dat106_32 : Array Nat := #[1081, 1233, 1577, 1746, 1177, 1233, 1690, 1746, 1081, 1594, 1577, 1594, 1177, 378, 1594, 59, 1081, 1746, 1577, 1746, 442, 442, 442, 59, 1081, 1338, 1577, 59, 442, 59, 59, 59]
private theorem r106_32 : insertionInterval 7 (reps7[106]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat106_32 (by decide +kernel)
private def dat106_64 : Array Nat := #[1081, 1233, 1321, 1490, 1177, 1233, 1434, 1490, 1081, 1338, 1321, 1338, 1177, 378, 1338, 59, 1081, 1490, 1321, 1490, 442, 442, 442, 59, 1081, 1338, 1321, 59, 442, 59, 59, 59]
private theorem r106_64 : insertionInterval 7 (reps7[106]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat106_64 (by decide +kernel)
private def dat106_96 : Array Nat := #[1081, 1233, 1808, 1808, 1177, 1233, 1808, 59, 1081, 1338, 1808, 59, 1177, 59, 59, 59, 1081, 1920, 1808, 59, 1920, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r106_96 : insertionInterval 7 (reps7[106]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat106_96 (by decide +kernel)
private theorem p106 : familyInterval 7 reps7 reps8 106 107 := singleton_family (join_interval (join_interval r106_0 r106_32) (join_interval r106_64 r106_96))
theorem residual_extension_7_106 : familyInterval 7 reps7 reps8 106 107 := p106
#print axioms residual_extension_7_106
end Erdos151.Order67.ResidualAtlas
