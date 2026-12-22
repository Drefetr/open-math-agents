import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat115_0 : Array Nat := #[1193, 1361, 1193, 2409829215971863933156, 1361, 1361, 1434, 1874, 1193, 1434, 1193, 1706, 1434, 1434, 1434, 634, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r115_0 : insertionInterval 7 (reps7[115]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat115_0 (by decide +kernel)
private def dat115_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r115_32 : insertionInterval 7 (reps7[115]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat115_32 (by decide +kernel)
private def dat115_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r115_64 : insertionInterval 7 (reps7[115]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat115_64 (by decide +kernel)
private def dat115_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r115_96 : insertionInterval 7 (reps7[115]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat115_96 (by decide +kernel)
private theorem p115 : familyInterval 7 reps7 reps8 115 116 := singleton_family (join_interval (join_interval r115_0 r115_32) (join_interval r115_64 r115_96))
theorem residual_extension_7_115 : familyInterval 7 reps7 reps8 115 116 := p115
#print axioms residual_extension_7_115
end Erdos151.Order67.ResidualAtlas
