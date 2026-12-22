import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat56_0 : Array Nat := #[2105, 3617, 3617, 3617, 2201, 3649, 3649, 3649, 2105, 3617, 3617, 3617, 2201, 2234, 2234, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_0 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat56_0 (by decide +kernel)
private def dat56_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_32 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat56_32 (by decide +kernel)
private def dat56_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_64 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat56_64 (by decide +kernel)
private def dat56_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_96 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat56_96 (by decide +kernel)
private def dat56_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_128 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat56_128 (by decide +kernel)
private def dat56_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_160 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat56_160 (by decide +kernel)
private def dat56_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_192 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat56_192 (by decide +kernel)
private def dat56_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r56_224 : insertionInterval 8 (reps8[56]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat56_224 (by decide +kernel)
private theorem p56 : familyInterval 8 reps8 reps9 56 57 := singleton_family (join_interval (join_interval (join_interval r56_0 r56_32) (join_interval r56_64 r56_96)) (join_interval (join_interval r56_128 r56_160) (join_interval r56_192 r56_224)))
theorem residual_extension_8_56 : familyInterval 8 reps8 reps9 56 57 := p56
#print axioms residual_extension_8_56
end Erdos151.Order67.ResidualAtlas
