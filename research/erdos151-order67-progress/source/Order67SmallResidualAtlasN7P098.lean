import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat98_0 : Array Nat := #[1081, 1329, 1193, 14656674524044720213108, 1113, 1361, 1673, 15248652554208684310940, 1081, 1329, 1193, 14677413601975881239348, 1673, 14650934678619029506788, 1673, 17444425477980248670548, 1081, 1329, 1146, 1394, 1113, 1361, 14807626300600109007276, 17453614932282661962060, 1081, 1329, 250, 250, 1706, 14823872904859929807140, 250, 59]
private theorem r98_0 : insertionInterval 7 (reps7[98]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat98_0 (by decide +kernel)
private def dat98_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1673, 378, 1081, 378, 1193, 378, 1673, 378, 1673, 59, 1081, 378, 1146, 378, 1113, 378, 12758342103678074258556, 59, 1081, 378, 250, 59, 1706, 59, 59, 59]
private theorem r98_32 : insertionInterval 7 (reps7[98]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat98_32 (by decide +kernel)
private def dat98_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_64 : insertionInterval 7 (reps7[98]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat98_64 (by decide +kernel)
private def dat98_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_96 : insertionInterval 7 (reps7[98]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat98_96 (by decide +kernel)
private theorem p98 : familyInterval 7 reps7 reps8 98 99 := singleton_family (join_interval (join_interval r98_0 r98_32) (join_interval r98_64 r98_96))
theorem residual_extension_7_98 : familyInterval 7 reps7 reps8 98 99 := p98
#print axioms residual_extension_7_98
end Erdos151.Order67.ResidualAtlas
