import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat118_0 : Array Nat := #[1338, 1842, 1450, 2401182304685299315052, 1242, 1490, 1242, 1490, 1338, 1338, 1450, 1450, 634, 634, 634, 634, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r118_0 : insertionInterval 7 (reps7[118]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat118_0 (by decide +kernel)
private def dat118_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r118_32 : insertionInterval 7 (reps7[118]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat118_32 (by decide +kernel)
private def dat118_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r118_64 : insertionInterval 7 (reps7[118]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat118_64 (by decide +kernel)
private def dat118_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r118_96 : insertionInterval 7 (reps7[118]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat118_96 (by decide +kernel)
private theorem p118 : familyInterval 7 reps7 reps8 118 119 := singleton_family (join_interval (join_interval r118_0 r118_32) (join_interval r118_64 r118_96))
theorem residual_extension_7_118 : familyInterval 7 reps7 reps8 118 119 := p118
#print axioms residual_extension_7_118
end Erdos151.Order67.ResidualAtlas
