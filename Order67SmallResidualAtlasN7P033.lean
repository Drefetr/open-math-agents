import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat33_0 : Array Nat := #[1081, 1617, 1193, 14345307871825580720172, 1113, 1617, 1417, 5813077939711452480500, 1081, 7861844792167450022988, 1193, 8034318718349062832540, 1417, 7436607307855812395932, 1417, 16992955800072231683116, 1081, 1617, 1146, 10536052127060519846884, 1113, 1617, 9798155621790320263596, 17140671053105015063468, 1081, 9937287163979701947252, 250, 250, 1450, 10498120427152387607380, 250, 59]
private theorem r33_0 : insertionInterval 7 (reps7[33]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat33_0 (by decide +kernel)
private def dat33_32 : Array Nat := #[1081, 1617, 1193, 12896692684746291970804, 1113, 1617, 1146, 17288208976903712310196, 1081, 12289247033381696309972, 1193, 17297427986078451172308, 1376, 1376, 1376, 59, 1081, 1617, 1146, 442, 1113, 1617, 1146, 59, 1081, 12462725692093277145636, 250, 59, 1376, 59, 59, 59]
private theorem r33_32 : insertionInterval 7 (reps7[33]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat33_32 (by decide +kernel)
private def dat33_64 : Array Nat := #[1081, 1146, 1193, 1450, 1113, 634, 1417, 634, 1081, 1450, 1193, 1450, 1417, 634, 1417, 59, 1081, 1146, 1146, 1146, 1113, 634, 1146, 59, 1081, 1146, 250, 59, 1450, 59, 59, 59]
private theorem r33_64 : insertionInterval 7 (reps7[33]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat33_64 (by decide +kernel)
private def dat33_96 : Array Nat := #[1081, 1146, 1193, 1146, 1113, 634, 1146, 59, 1081, 1146, 1193, 59, 1376, 59, 59, 59, 1081, 1146, 1146, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r33_96 : insertionInterval 7 (reps7[33]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat33_96 (by decide +kernel)
private theorem p33 : familyInterval 7 reps7 reps8 33 34 := singleton_family (join_interval (join_interval r33_0 r33_32) (join_interval r33_64 r33_96))
theorem residual_extension_7_33 : familyInterval 7 reps7 reps8 33 34 := p33
#print axioms residual_extension_7_33
end Erdos151.Order67.ResidualAtlas
