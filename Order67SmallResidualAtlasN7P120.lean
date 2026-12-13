import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat120_0 : Array Nat := #[1081, 1617, 1193, 1441, 1113, 1617, 14924144272936847148044, 14779924544936485686260, 1081, 1441, 1193, 1441, 1626, 14946010526210761690084, 1450, 17461719300551490470060, 1081, 1617, 1626, 14822715910764227597020, 1113, 1617, 1626, 10534424102181340746668, 1081, 10378275417435872433004, 1626, 15238922404064294668684, 1626, 490, 250, 59]
private theorem r120_0 : insertionInterval 7 (reps7[120]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat120_0 (by decide +kernel)
private def dat120_32 : Array Nat := #[1081, 1617, 1193, 1626, 1113, 1617, 1626, 1626, 1081, 14935197532489152238364, 1193, 15248109747308157012356, 1626, 1626, 378, 59, 1081, 1617, 442, 442, 1113, 1617, 442, 59, 1081, 1626, 442, 59, 1626, 59, 59, 59]
private theorem r120_32 : insertionInterval 7 (reps7[120]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat120_32 (by decide +kernel)
private def dat120_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r120_64 : insertionInterval 7 (reps7[120]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat120_64 (by decide +kernel)
private def dat120_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r120_96 : insertionInterval 7 (reps7[120]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat120_96 (by decide +kernel)
private theorem p120 : familyInterval 7 reps7 reps8 120 121 := singleton_family (join_interval (join_interval r120_0 r120_32) (join_interval r120_64 r120_96))
theorem residual_extension_7_120 : familyInterval 7 reps7 reps8 120 121 := p120
#print axioms residual_extension_7_120
end Erdos151.Order67.ResidualAtlas
