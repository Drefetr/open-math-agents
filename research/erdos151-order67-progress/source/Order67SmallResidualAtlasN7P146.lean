import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat146_0 : Array Nat := #[1081, 1329, 1577, 14787999489177090624684, 1113, 1490, 1225, 14970832529522857935604, 1081, 1329, 1577, 8010104569045517929332, 634, 634, 634, 634, 1081, 1329, 1577, 1842, 1113, 1842, 1594, 1842, 1081, 1329, 1577, 1842, 250, 250, 250, 59]
private theorem r146_0 : insertionInterval 7 (reps7[146]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat146_0 (by decide +kernel)
private def dat146_32 : Array Nat := #[1081, 826, 1577, 826, 1113, 826, 1225, 826, 1081, 826, 1577, 826, 634, 378, 634, 59, 1081, 826, 1577, 826, 1113, 442, 1594, 59, 1081, 826, 1577, 59, 250, 59, 59, 59]
private theorem r146_32 : insertionInterval 7 (reps7[146]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat146_32 (by decide +kernel)
private def dat146_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r146_64 : insertionInterval 7 (reps7[146]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat146_64 (by decide +kernel)
private def dat146_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r146_96 : insertionInterval 7 (reps7[146]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat146_96 (by decide +kernel)
private theorem p146 : familyInterval 7 reps7 reps8 146 147 := singleton_family (join_interval (join_interval r146_0 r146_32) (join_interval r146_64 r146_96))
theorem residual_extension_7_146 : familyInterval 7 reps7 reps8 146 147 := p146
#print axioms residual_extension_7_146
end Erdos151.Order67.ResidualAtlas
