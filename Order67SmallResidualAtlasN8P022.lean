import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat22_0 : Array Nat := #[2105, 2385, 2217, 2721, 2137, 2385, 3393, 3393, 2105, 2721, 2217, 2721, 2234, 3410, 2730, 5115099467965006823325700, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_0 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat22_0 (by decide +kernel)
private def dat22_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_32 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat22_32 (by decide +kernel)
private def dat22_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_64 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat22_64 (by decide +kernel)
private def dat22_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_96 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat22_96 (by decide +kernel)
private def dat22_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_128 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat22_128 (by decide +kernel)
private def dat22_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_160 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat22_160 (by decide +kernel)
private def dat22_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_192 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat22_192 (by decide +kernel)
private def dat22_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_224 : insertionInterval 8 (reps8[22]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat22_224 (by decide +kernel)
private theorem p22 : familyInterval 8 reps8 reps9 22 23 := singleton_family (join_interval (join_interval (join_interval r22_0 r22_32) (join_interval r22_64 r22_96)) (join_interval (join_interval r22_128 r22_160) (join_interval r22_192 r22_224)))
theorem residual_extension_8_22 : familyInterval 8 reps8 reps9 22 23 := p22
#print axioms residual_extension_8_22
end Erdos151.Order67.ResidualAtlas
