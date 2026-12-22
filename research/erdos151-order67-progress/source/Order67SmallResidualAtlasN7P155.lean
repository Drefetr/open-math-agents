import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat155_0 : Array Nat := #[1113, 1137, 1417, 1441, 1113, 1626, 1417, 490, 1561, 1441, 1417, 1441, 1561, 490, 1417, 490, 1113, 1137, 1626, 1506, 1113, 1626, 1626, 250, 1561, 10360981594864630633540, 1626, 17452531957307628126780, 1561, 1626, 1626, 59]
private theorem r155_0 : insertionInterval 7 (reps7[155]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat155_0 (by decide +kernel)
private def dat155_32 : Array Nat := #[1113, 1137, 1626, 1506, 1113, 1626, 1626, 378, 1561, 12721588375553189614660, 1626, 17461719300551490470460, 1561, 1626, 1626, 59, 1113, 1137, 474, 474, 1113, 1626, 474, 59, 1561, 12464346987993481874004, 474, 59, 1561, 59, 59, 59]
private theorem r155_32 : insertionInterval 7 (reps7[155]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat155_32 (by decide +kernel)
private def dat155_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r155_64 : insertionInterval 7 (reps7[155]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat155_64 (by decide +kernel)
private def dat155_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r155_96 : insertionInterval 7 (reps7[155]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat155_96 (by decide +kernel)
private theorem p155 : familyInterval 7 reps7 reps8 155 156 := singleton_family (join_interval (join_interval r155_0 r155_32) (join_interval r155_64 r155_96))
theorem residual_extension_7_155 : familyInterval 7 reps7 reps8 155 156 := p155
#print axioms residual_extension_7_155
end Erdos151.Order67.ResidualAtlas
