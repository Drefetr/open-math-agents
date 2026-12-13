import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat34_0 : Array Nat := #[2105, 2385, 2217, 3746, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_0 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat34_0 (by decide +kernel)
private def dat34_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_32 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat34_32 (by decide +kernel)
private def dat34_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_64 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat34_64 (by decide +kernel)
private def dat34_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_96 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat34_96 (by decide +kernel)
private def dat34_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_128 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat34_128 (by decide +kernel)
private def dat34_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_160 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat34_160 (by decide +kernel)
private def dat34_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_192 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat34_192 (by decide +kernel)
private def dat34_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r34_224 : insertionInterval 8 (reps8[34]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat34_224 (by decide +kernel)
private theorem p34 : familyInterval 8 reps8 reps9 34 35 := singleton_family (join_interval (join_interval (join_interval r34_0 r34_32) (join_interval r34_64 r34_96)) (join_interval (join_interval r34_128 r34_160) (join_interval r34_192 r34_224)))
theorem residual_extension_8_34 : familyInterval 8 reps8 reps9 34 35 := p34
#print axioms residual_extension_8_34
end Erdos151.Order67.ResidualAtlas
