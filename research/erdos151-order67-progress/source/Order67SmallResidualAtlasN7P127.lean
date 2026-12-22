import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat127_0 : Array Nat := #[1081, 1617, 1321, 1890, 1113, 1617, 14925845789720961385604, 12712371477440776112972, 1081, 12721423712142059113604, 1321, 14935202018496594608972, 1177, 1746, 1450, 17462261843569226580092, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r127_0 : insertionInterval 7 (reps7[127]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat127_0 (by decide +kernel)
private def dat127_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r127_32 : insertionInterval 7 (reps7[127]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat127_32 (by decide +kernel)
private def dat127_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r127_64 : insertionInterval 7 (reps7[127]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat127_64 (by decide +kernel)
private def dat127_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r127_96 : insertionInterval 7 (reps7[127]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat127_96 (by decide +kernel)
private theorem p127 : familyInterval 7 reps7 reps8 127 128 := singleton_family (join_interval (join_interval r127_0 r127_32) (join_interval r127_64 r127_96))
theorem residual_extension_7_127 : familyInterval 7 reps7 reps8 127 128 := p127
#print axioms residual_extension_7_127
end Erdos151.Order67.ResidualAtlas
