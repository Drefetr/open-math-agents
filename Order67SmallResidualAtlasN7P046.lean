import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat46_0 : Array Nat := #[1081, 1825, 1825, 1825, 1113, 14943665134318061621764, 14943667377321782346244, 14943848929781271790020, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r46_0 : insertionInterval 7 (reps7[46]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat46_0 (by decide +kernel)
private def dat46_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r46_32 : insertionInterval 7 (reps7[46]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat46_32 (by decide +kernel)
private def dat46_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r46_64 : insertionInterval 7 (reps7[46]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat46_64 (by decide +kernel)
private def dat46_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r46_96 : insertionInterval 7 (reps7[46]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat46_96 (by decide +kernel)
private theorem p46 : familyInterval 7 reps7 reps8 46 47 := singleton_family (join_interval (join_interval r46_0 r46_32) (join_interval r46_64 r46_96))
theorem residual_extension_7_46 : familyInterval 7 reps7 reps8 46 47 := p46
#print axioms residual_extension_7_46
end Erdos151.Order67.ResidualAtlas
