import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat31_0 : Array Nat := #[2153, 3345, 2153, 621925172635459826497556, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_0 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat31_0 (by decide +kernel)
private def dat31_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_32 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat31_32 (by decide +kernel)
private def dat31_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_64 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat31_64 (by decide +kernel)
private def dat31_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_96 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat31_96 (by decide +kernel)
private def dat31_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_128 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat31_128 (by decide +kernel)
private def dat31_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_160 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat31_160 (by decide +kernel)
private def dat31_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_192 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat31_192 (by decide +kernel)
private def dat31_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r31_224 : insertionInterval 8 (reps8[31]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat31_224 (by decide +kernel)
private theorem p31 : familyInterval 8 reps8 reps9 31 32 := singleton_family (join_interval (join_interval (join_interval r31_0 r31_32) (join_interval r31_64 r31_96)) (join_interval (join_interval r31_128 r31_160) (join_interval r31_192 r31_224)))
theorem residual_extension_8_31 : familyInterval 8 reps8 reps9 31 32 := p31
#print axioms residual_extension_8_31
end Erdos151.Order67.ResidualAtlas
