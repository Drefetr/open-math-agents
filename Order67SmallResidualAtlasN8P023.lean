import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat23_0 : Array Nat := #[2201, 2657, 2217, 2657, 2201, 3649, 3649, 3649, 2201, 250, 2217, 250, 2201, 250, 2458, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_0 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat23_0 (by decide +kernel)
private def dat23_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_32 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat23_32 (by decide +kernel)
private def dat23_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_64 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat23_64 (by decide +kernel)
private def dat23_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_96 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat23_96 (by decide +kernel)
private def dat23_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_128 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat23_128 (by decide +kernel)
private def dat23_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_160 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat23_160 (by decide +kernel)
private def dat23_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_192 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat23_192 (by decide +kernel)
private def dat23_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r23_224 : insertionInterval 8 (reps8[23]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat23_224 (by decide +kernel)
private theorem p23 : familyInterval 8 reps8 reps9 23 24 := singleton_family (join_interval (join_interval (join_interval r23_0 r23_32) (join_interval r23_64 r23_96)) (join_interval (join_interval r23_128 r23_160) (join_interval r23_192 r23_224)))
theorem residual_extension_8_23 : familyInterval 8 reps8 reps9 23 24 := p23
#print axioms residual_extension_8_23
end Erdos151.Order67.ResidualAtlas
