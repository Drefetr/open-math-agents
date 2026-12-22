import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat29_0 : Array Nat := #[2105, 2609, 2249, 3617, 2137, 1485831627669039199850612, 2249, 3719059187596841444868124, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_0 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat29_0 (by decide +kernel)
private def dat29_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_32 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat29_32 (by decide +kernel)
private def dat29_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_64 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat29_64 (by decide +kernel)
private def dat29_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_96 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat29_96 (by decide +kernel)
private def dat29_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_128 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat29_128 (by decide +kernel)
private def dat29_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_160 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat29_160 (by decide +kernel)
private def dat29_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_192 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat29_192 (by decide +kernel)
private def dat29_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r29_224 : insertionInterval 8 (reps8[29]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat29_224 (by decide +kernel)
private theorem p29 : familyInterval 8 reps8 reps9 29 30 := singleton_family (join_interval (join_interval (join_interval r29_0 r29_32) (join_interval r29_64 r29_96)) (join_interval (join_interval r29_128 r29_160) (join_interval r29_192 r29_224)))
theorem residual_extension_8_29 : familyInterval 8 reps8 reps9 29 30 := p29
#print axioms residual_extension_8_29
end Erdos151.Order67.ResidualAtlas
