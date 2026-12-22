import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat122_0 : Array Nat := #[1081, 1329, 1225, 14804095678603365850196, 1225, 5362244875785028016980, 1225, 12158762006654684858844, 1081, 1329, 1338, 1842, 1338, 1842, 634, 634, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r122_0 : insertionInterval 7 (reps7[122]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat122_0 (by decide +kernel)
private def dat122_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r122_32 : insertionInterval 7 (reps7[122]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat122_32 (by decide +kernel)
private def dat122_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r122_64 : insertionInterval 7 (reps7[122]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat122_64 (by decide +kernel)
private def dat122_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r122_96 : insertionInterval 7 (reps7[122]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat122_96 (by decide +kernel)
private theorem p122 : familyInterval 7 reps7 reps8 122 123 := singleton_family (join_interval (join_interval r122_0 r122_32) (join_interval r122_64 r122_96))
theorem residual_extension_7_122 : familyInterval 7 reps7 reps8 122 123 := p122
#print axioms residual_extension_7_122
end Erdos151.Order67.ResidualAtlas
