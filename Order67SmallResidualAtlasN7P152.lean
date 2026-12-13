import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat152_0 : Array Nat := #[1561, 1425, 1129, 1506, 1561, 1425, 1642, 1938, 1561, 1425, 1642, 1938, 1561, 1425, 634, 634, 1561, 1642, 1129, 1642, 1561, 1938, 1642, 698, 1561, 1642, 1642, 1642, 1561, 1938, 634, 59]
private theorem r152_0 : insertionInterval 7 (reps7[152]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat152_0 (by decide +kernel)
private def dat152_32 : Array Nat := #[1561, 1642, 1129, 1642, 1561, 1642, 1642, 1642, 1561, 1938, 1642, 858, 1561, 1938, 634, 59, 1561, 922, 1129, 922, 1561, 922, 1642, 59, 1561, 922, 1642, 59, 1561, 59, 59, 59]
private theorem r152_32 : insertionInterval 7 (reps7[152]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat152_32 (by decide +kernel)
private def dat152_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r152_64 : insertionInterval 7 (reps7[152]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat152_64 (by decide +kernel)
private def dat152_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r152_96 : insertionInterval 7 (reps7[152]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat152_96 (by decide +kernel)
private theorem p152 : familyInterval 7 reps7 reps8 152 153 := singleton_family (join_interval (join_interval r152_0 r152_32) (join_interval r152_64 r152_96))
theorem residual_extension_7_152 : familyInterval 7 reps7 reps8 152 153 := p152
#print axioms residual_extension_7_152
end Erdos151.Order67.ResidualAtlas
