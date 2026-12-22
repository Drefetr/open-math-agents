import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat150_0 : Array Nat := #[1081, 1441, 1441, 1441, 1113, 1473, 1473, 1473, 1081, 1441, 1441, 1441, 1561, 14946010526210761690220, 14946010658152157054060, 17462185581442706280564, 1081, 1146, 1146, 250, 1113, 1626, 1626, 250, 1081, 1594, 1594, 250, 1561, 1594, 1594, 59]
private theorem r150_0 : insertionInterval 7 (reps7[150]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat150_0 (by decide +kernel)
private def dat150_32 : Array Nat := #[1081, 1146, 1146, 378, 1113, 1626, 1626, 378, 1081, 1594, 1594, 378, 1561, 1594, 1594, 59, 1081, 1146, 1146, 250, 1113, 1626, 1626, 59, 1081, 1594, 1594, 59, 1561, 59, 59, 59]
private theorem r150_32 : insertionInterval 7 (reps7[150]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat150_32 (by decide +kernel)
private def dat150_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r150_64 : insertionInterval 7 (reps7[150]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat150_64 (by decide +kernel)
private def dat150_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r150_96 : insertionInterval 7 (reps7[150]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat150_96 (by decide +kernel)
private theorem p150 : familyInterval 7 reps7 reps8 150 151 := singleton_family (join_interval (join_interval r150_0 r150_32) (join_interval r150_64 r150_96))
theorem residual_extension_7_150 : familyInterval 7 reps7 reps8 150 151 := p150
#print axioms residual_extension_7_150
end Erdos151.Order67.ResidualAtlas
