import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat123_0 : Array Nat := #[1177, 1890, 1129, 1890, 1177, 5517991402132943147508, 442, 442, 1177, 8017489195355812139508, 730, 730, 1177, 7437065275343662747868, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r123_0 : insertionInterval 7 (reps7[123]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat123_0 (by decide +kernel)
private def dat123_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r123_32 : insertionInterval 7 (reps7[123]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat123_32 (by decide +kernel)
private def dat123_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r123_64 : insertionInterval 7 (reps7[123]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat123_64 (by decide +kernel)
private def dat123_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r123_96 : insertionInterval 7 (reps7[123]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat123_96 (by decide +kernel)
private theorem p123 : familyInterval 7 reps7 reps8 123 124 := singleton_family (join_interval (join_interval r123_0 r123_32) (join_interval r123_64 r123_96))
theorem residual_extension_7_123 : familyInterval 7 reps7 reps8 123 124 := p123
#print axioms residual_extension_7_123
end Erdos151.Order67.ResidualAtlas
