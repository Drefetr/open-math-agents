import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat41_0 : Array Nat := #[1081, 1890, 1129, 1890, 1177, 14510779138132921029460, 12712156279925476262436, 12729661209826748858844, 1081, 8017421641361401059772, 250, 250, 1177, 14657250976000932579556, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_0 : insertionInterval 7 (reps7[41]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat41_0 (by decide +kernel)
private def dat41_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_32 : insertionInterval 7 (reps7[41]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat41_32 (by decide +kernel)
private def dat41_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_64 : insertionInterval 7 (reps7[41]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat41_64 (by decide +kernel)
private def dat41_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_96 : insertionInterval 7 (reps7[41]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat41_96 (by decide +kernel)
private theorem p41 : familyInterval 7 reps7 reps8 41 42 := singleton_family (join_interval (join_interval r41_0 r41_32) (join_interval r41_64 r41_96))
theorem residual_extension_7_41 : familyInterval 7 reps7 reps8 41 42 := p41
#print axioms residual_extension_7_41
end Erdos151.Order67.ResidualAtlas
