import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat137_0 : Array Nat := #[1417, 1585, 1417, 3139513686634149942292, 1417, 1434, 1417, 1482, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r137_0 : insertionInterval 7 (reps7[137]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat137_0 (by decide +kernel)
private def dat137_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r137_32 : insertionInterval 7 (reps7[137]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat137_32 (by decide +kernel)
private def dat137_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r137_64 : insertionInterval 7 (reps7[137]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat137_64 (by decide +kernel)
private def dat137_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r137_96 : insertionInterval 7 (reps7[137]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat137_96 (by decide +kernel)
private theorem p137 : familyInterval 7 reps7 reps8 137 138 := singleton_family (join_interval (join_interval r137_0 r137_32) (join_interval r137_64 r137_96))
theorem residual_extension_7_137 : familyInterval 7 reps7 reps8 137 138 := p137
#print axioms residual_extension_7_137
end Erdos151.Order67.ResidualAtlas
