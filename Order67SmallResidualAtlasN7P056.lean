import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat56_0 : Array Nat := #[1081, 1809, 1129, 14942446259158200752548, 1225, 1809, 1225, 14943270498704107307468, 1081, 1809, 1258, 1842, 1809, 1809, 14935033132960812925516, 17462261843569226580060, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_0 : insertionInterval 7 (reps7[56]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat56_0 (by decide +kernel)
private def dat56_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_32 : insertionInterval 7 (reps7[56]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat56_32 (by decide +kernel)
private def dat56_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_64 : insertionInterval 7 (reps7[56]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat56_64 (by decide +kernel)
private def dat56_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_96 : insertionInterval 7 (reps7[56]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat56_96 (by decide +kernel)
private theorem p56 : familyInterval 7 reps7 reps8 56 57 := singleton_family (join_interval (join_interval r56_0 r56_32) (join_interval r56_64 r56_96))
theorem residual_extension_7_56 : familyInterval 7 reps7 reps8 56 57 := p56
#print axioms residual_extension_7_56
end Erdos151.Order67.ResidualAtlas
