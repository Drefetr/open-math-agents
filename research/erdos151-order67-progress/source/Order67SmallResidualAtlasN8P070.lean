import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat70_0 : Array Nat := #[2201, 2385, 2217, 2530, 2201, 2385, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_0 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat70_0 (by decide +kernel)
private def dat70_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_32 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat70_32 (by decide +kernel)
private def dat70_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_64 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat70_64 (by decide +kernel)
private def dat70_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_96 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat70_96 (by decide +kernel)
private def dat70_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_128 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat70_128 (by decide +kernel)
private def dat70_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_160 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat70_160 (by decide +kernel)
private def dat70_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_192 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat70_192 (by decide +kernel)
private def dat70_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r70_224 : insertionInterval 8 (reps8[70]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat70_224 (by decide +kernel)
private theorem p70 : familyInterval 8 reps8 reps9 70 71 := singleton_family (join_interval (join_interval (join_interval r70_0 r70_32) (join_interval r70_64 r70_96)) (join_interval (join_interval r70_128 r70_160) (join_interval r70_192 r70_224)))
theorem residual_extension_8_70 : familyInterval 8 reps8 reps9 70 71 := p70
#print axioms residual_extension_8_70
end Erdos151.Order67.ResidualAtlas
