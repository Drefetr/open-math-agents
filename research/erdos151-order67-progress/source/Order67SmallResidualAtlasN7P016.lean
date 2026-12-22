import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat16_0 : Array Nat := #[1081, 1921, 1921, 1921, 1113, 1921, 1921, 1921, 1081, 1921, 1921, 1921, 1921, 1921, 1921, 1921, 1081, 1146, 1146, 1146, 1113, 9795404511204317667508, 9795978720156807467188, 4872478681245415057500, 1081, 1146, 1146, 250, 9771192209045453867364, 9795480774426053583132, 9796057226382264107292, 59]
private theorem r16_0 : insertionInterval 7 (reps7[16]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat16_0 (by decide +kernel)
private def dat16_32 : Array Nat := #[1081, 1146, 1146, 1146, 1113, 1146, 1146, 378, 1081, 12304125667643804950708, 12304699876596294750388, 7234238233907059959900, 12270690002244140075364, 12304235575925361615132, 12304812027881572139292, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 14946010658152157053012, 59, 59, 59]
private theorem r16_32 : insertionInterval 7 (reps7[16]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat16_32 (by decide +kernel)
private def dat16_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r16_64 : insertionInterval 7 (reps7[16]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat16_64 (by decide +kernel)
private def dat16_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r16_96 : insertionInterval 7 (reps7[16]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat16_96 (by decide +kernel)
private theorem p16 : familyInterval 7 reps7 reps8 16 17 := singleton_family (join_interval (join_interval r16_0 r16_32) (join_interval r16_64 r16_96))
theorem residual_extension_7_16 : familyInterval 7 reps7 reps8 16 17 := p16
#print axioms residual_extension_7_16
end Erdos151.Order67.ResidualAtlas
