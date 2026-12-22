import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat140_0 : Array Nat := #[1081, 1585, 1225, 14363175903349563916812, 1225, 14510713827142222840332, 1225, 14474513330934931161292, 1081, 1585, 1210, 1714, 1210, 1714, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r140_0 : insertionInterval 7 (reps7[140]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat140_0 (by decide +kernel)
private def dat140_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r140_32 : insertionInterval 7 (reps7[140]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat140_32 (by decide +kernel)
private def dat140_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r140_64 : insertionInterval 7 (reps7[140]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat140_64 (by decide +kernel)
private def dat140_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r140_96 : insertionInterval 7 (reps7[140]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat140_96 (by decide +kernel)
private theorem p140 : familyInterval 7 reps7 reps8 140 141 := singleton_family (join_interval (join_interval r140_0 r140_32) (join_interval r140_64 r140_96))
theorem residual_extension_7_140 : familyInterval 7 reps7 reps8 140 141 := p140
#print axioms residual_extension_7_140
end Erdos151.Order67.ResidualAtlas
