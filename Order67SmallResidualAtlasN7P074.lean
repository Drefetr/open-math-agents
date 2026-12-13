import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat74_0 : Array Nat := #[1081, 1329, 1193, 14933225799177514130292, 1113, 14943023371371145075572, 1738, 14971951392555432706724, 1081, 1329, 1193, 14660018447867420182900, 378, 378, 378, 378, 1081, 1329, 442, 442, 1113, 14807626168658713643380, 442, 442, 1081, 1329, 442, 442, 378, 378, 250, 59]
private theorem r74_0 : insertionInterval 7 (reps7[74]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat74_0 (by decide +kernel)
private def dat74_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r74_32 : insertionInterval 7 (reps7[74]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat74_32 (by decide +kernel)
private def dat74_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r74_64 : insertionInterval 7 (reps7[74]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat74_64 (by decide +kernel)
private def dat74_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r74_96 : insertionInterval 7 (reps7[74]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat74_96 (by decide +kernel)
private theorem p74 : familyInterval 7 reps7 reps8 74 75 := singleton_family (join_interval (join_interval r74_0 r74_32) (join_interval r74_64 r74_96))
theorem residual_extension_7_74 : familyInterval 7 reps7 reps8 74 75 := p74
#print axioms residual_extension_7_74
end Erdos151.Order67.ResidualAtlas
