import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat129_0 : Array Nat := #[1081, 1201, 1321, 1441, 1113, 1233, 1609, 14927487801484965942348, 1081, 1201, 1321, 1441, 1338, 1458, 15230710635503172026676, 17461647524432161865996, 1081, 442, 1321, 442, 1113, 442, 1609, 442, 1081, 442, 1321, 442, 1338, 250, 17453614932282661962156, 59]
private theorem r129_0 : insertionInterval 7 (reps7[129]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat129_0 (by decide +kernel)
private def dat129_32 : Array Nat := #[1081, 1201, 1609, 14970116351628593994516, 1113, 1233, 1609, 12895472094897772792860, 1081, 1201, 1626, 15247999972066971455892, 378, 378, 378, 59, 1081, 442, 1609, 442, 1113, 442, 1609, 59, 1081, 442, 1626, 59, 378, 59, 59, 59]
private theorem r129_32 : insertionInterval 7 (reps7[129]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat129_32 (by decide +kernel)
private def dat129_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r129_64 : insertionInterval 7 (reps7[129]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat129_64 (by decide +kernel)
private def dat129_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r129_96 : insertionInterval 7 (reps7[129]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat129_96 (by decide +kernel)
private theorem p129 : familyInterval 7 reps7 reps8 129 130 := singleton_family (join_interval (join_interval r129_0 r129_32) (join_interval r129_64 r129_96))
theorem residual_extension_7_129 : familyInterval 7 reps7 reps8 129 130 := p129
#print axioms residual_extension_7_129
end Erdos151.Order67.ResidualAtlas
