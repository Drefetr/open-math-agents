import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat101_0 : Array Nat := #[1177, 1233, 1193, 1249, 1177, 1233, 442, 442, 1177, 474, 1193, 474, 1177, 474, 442, 250, 1305, 1361, 1321, 1377, 1305, 1361, 442, 442, 1305, 474, 1321, 474, 1305, 474, 442, 59]
private theorem r101_0 : insertionInterval 7 (reps7[101]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat101_0 (by decide +kernel)
private def dat101_32 : Array Nat := #[1177, 1233, 1193, 1249, 1177, 1233, 442, 442, 1177, 474, 1193, 474, 1177, 474, 442, 59, 1561, 1617, 1577, 1633, 1561, 1617, 442, 59, 1561, 474, 1577, 59, 1561, 59, 59, 59]
private theorem r101_32 : insertionInterval 7 (reps7[101]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat101_32 (by decide +kernel)
private def dat101_64 : Array Nat := #[1177, 1233, 1193, 1249, 1177, 1233, 442, 442, 1177, 474, 1193, 474, 1177, 474, 442, 59, 1305, 1361, 1321, 1377, 1305, 1361, 442, 59, 1305, 474, 1321, 59, 1305, 59, 59, 59]
private theorem r101_64 : insertionInterval 7 (reps7[101]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat101_64 (by decide +kernel)
private def dat101_96 : Array Nat := #[1177, 1233, 1193, 1249, 1177, 1233, 442, 59, 1177, 474, 1193, 59, 1177, 59, 59, 59, 1920, 1920, 1920, 59, 1920, 59, 59, 59, 1920, 59, 59, 59, 59, 59, 59, 59]
private theorem r101_96 : insertionInterval 7 (reps7[101]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat101_96 (by decide +kernel)
private theorem p101 : familyInterval 7 reps7 reps8 101 102 := singleton_family (join_interval (join_interval r101_0 r101_32) (join_interval r101_64 r101_96))
theorem residual_extension_7_101 : familyInterval 7 reps7 reps8 101 102 := p101
#print axioms residual_extension_7_101
end Erdos151.Order67.ResidualAtlas
