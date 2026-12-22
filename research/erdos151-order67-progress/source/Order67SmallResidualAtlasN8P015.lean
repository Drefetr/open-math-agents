import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat15_0 : Array Nat := #[2105, 2641, 2345, 2914, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_0 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat15_0 (by decide +kernel)
private def dat15_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_32 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat15_32 (by decide +kernel)
private def dat15_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_64 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat15_64 (by decide +kernel)
private def dat15_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_96 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat15_96 (by decide +kernel)
private def dat15_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_128 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat15_128 (by decide +kernel)
private def dat15_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_160 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat15_160 (by decide +kernel)
private def dat15_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_192 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat15_192 (by decide +kernel)
private def dat15_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r15_224 : insertionInterval 8 (reps8[15]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat15_224 (by decide +kernel)
private theorem p15 : familyInterval 8 reps8 reps9 15 16 := singleton_family (join_interval (join_interval (join_interval r15_0 r15_32) (join_interval r15_64 r15_96)) (join_interval (join_interval r15_128 r15_160) (join_interval r15_192 r15_224)))
theorem residual_extension_8_15 : familyInterval 8 reps8 reps9 15 16 := p15
#print axioms residual_extension_8_15
end Erdos151.Order67.ResidualAtlas
