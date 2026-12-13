import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat29_0 : Array Nat := #[1081, 1394, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11, 35, 35, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11]
private theorem r29_0 : insertionInterval 7 (reps7[29]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat29_0 (by decide +kernel)
private def dat29_32 : Array Nat := #[43, 43, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11, 35, 35, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11]
private theorem r29_32 : insertionInterval 7 (reps7[29]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat29_32 (by decide +kernel)
private def dat29_64 : Array Nat := #[51, 51, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11, 35, 35, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11]
private theorem r29_64 : insertionInterval 7 (reps7[29]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat29_64 (by decide +kernel)
private def dat29_96 : Array Nat := #[43, 43, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11, 35, 35, 11, 11, 19, 19, 11, 11, 27, 27, 11, 11, 19, 19, 11, 11]
private theorem r29_96 : insertionInterval 7 (reps7[29]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat29_96 (by decide +kernel)
private theorem p29 : familyInterval 7 reps7 reps8 29 30 := singleton_family (join_interval (join_interval r29_0 r29_32) (join_interval r29_64 r29_96))
theorem residual_extension_7_29 : familyInterval 7 reps7 reps8 29 30 := p29
#print axioms residual_extension_7_29
end Erdos151.Order67.ResidualAtlas
