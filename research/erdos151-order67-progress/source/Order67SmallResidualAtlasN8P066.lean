import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat66_0 : Array Nat := #[2105, 2609, 2217, 4434901760317502933047460, 2137, 3153, 2377, 3783699335473347205073044, 2105, 2609, 2217, 4428145562921242032408724, 2441, 3601, 2441, 490, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_0 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat66_0 (by decide +kernel)
private def dat66_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_32 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat66_32 (by decide +kernel)
private def dat66_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_64 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat66_64 (by decide +kernel)
private def dat66_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_96 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat66_96 (by decide +kernel)
private def dat66_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_128 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat66_128 (by decide +kernel)
private def dat66_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_160 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat66_160 (by decide +kernel)
private def dat66_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_192 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat66_192 (by decide +kernel)
private def dat66_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r66_224 : insertionInterval 8 (reps8[66]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat66_224 (by decide +kernel)
private theorem p66 : familyInterval 8 reps8 reps9 66 67 := singleton_family (join_interval (join_interval (join_interval r66_0 r66_32) (join_interval r66_64 r66_96)) (join_interval (join_interval r66_128 r66_160) (join_interval r66_192 r66_224)))
theorem residual_extension_8_66 : familyInterval 8 reps8 reps9 66 67 := p66
#print axioms residual_extension_8_66
end Erdos151.Order67.ResidualAtlas
