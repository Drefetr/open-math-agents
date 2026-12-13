import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat121_0 : Array Nat := #[1081, 1617, 1193, 14916071570604800770796, 1113, 1617, 1417, 14927597972550345884716, 1081, 12721423712142059113500, 1193, 14660018711750211371348, 1417, 14934053600591347745620, 1417, 17461653857619272040676, 1081, 1617, 1146, 1650, 1113, 1617, 14804919918149272405116, 17462228066572013437164, 1081, 1650, 250, 250, 1450, 17323911262984192688404, 250, 59]
private theorem r121_0 : insertionInterval 7 (reps7[121]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat121_0 (by decide +kernel)
private def dat121_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_32 : insertionInterval 7 (reps7[121]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat121_32 (by decide +kernel)
private def dat121_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r121_64 : insertionInterval 7 (reps7[121]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat121_64 (by decide +kernel)
private def dat121_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_96 : insertionInterval 7 (reps7[121]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat121_96 (by decide +kernel)
private theorem p121 : familyInterval 7 reps7 reps8 121 122 := singleton_family (join_interval (join_interval r121_0 r121_32) (join_interval r121_64 r121_96))
theorem residual_extension_7_121 : familyInterval 7 reps7 reps8 121 122 := p121
#print axioms residual_extension_7_121
end Erdos151.Order67.ResidualAtlas
