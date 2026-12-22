import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat141_0 : Array Nat := #[1081, 1585, 1193, 12730034603425808878660, 1113, 1874, 1353, 14807626300600109007828, 1081, 1585, 1193, 12306538612981302888996, 250, 250, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r141_0 : insertionInterval 7 (reps7[141]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat141_0 (by decide +kernel)
private def dat141_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r141_32 : insertionInterval 7 (reps7[141]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat141_32 (by decide +kernel)
private def dat141_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r141_64 : insertionInterval 7 (reps7[141]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat141_64 (by decide +kernel)
private def dat141_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r141_96 : insertionInterval 7 (reps7[141]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat141_96 (by decide +kernel)
private theorem p141 : familyInterval 7 reps7 reps8 141 142 := singleton_family (join_interval (join_interval r141_0 r141_32) (join_interval r141_64 r141_96))
theorem residual_extension_7_141 : familyInterval 7 reps7 reps8 141 142 := p141
#print axioms residual_extension_7_141
end Erdos151.Order67.ResidualAtlas
