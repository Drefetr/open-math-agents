import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat41_0 : Array Nat := #[2105, 2225, 2345, 3265, 2137, 2257, 2825, 3265, 2105, 2225, 2345, 3757389927798014916827284, 2825, 3282, 2825, 5079671890236781958332444, 2105, 250, 2345, 250, 2137, 250, 2825, 250, 2105, 250, 2345, 250, 2825, 250, 2825, 67]
private theorem r41_0 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat41_0 (by decide +kernel)
private def dat41_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r41_32 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat41_32 (by decide +kernel)
private def dat41_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r41_64 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat41_64 (by decide +kernel)
private def dat41_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r41_96 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat41_96 (by decide +kernel)
private def dat41_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r41_128 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat41_128 (by decide +kernel)
private def dat41_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r41_160 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat41_160 (by decide +kernel)
private def dat41_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r41_192 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat41_192 (by decide +kernel)
private def dat41_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r41_224 : insertionInterval 8 (reps8[41]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat41_224 (by decide +kernel)
private theorem p41 : familyInterval 8 reps8 reps9 41 42 := singleton_family (join_interval (join_interval (join_interval r41_0 r41_32) (join_interval r41_64 r41_96)) (join_interval (join_interval r41_128 r41_160) (join_interval r41_192 r41_224)))
theorem residual_extension_8_41 : familyInterval 8 reps8 reps9 41 42 := p41
#print axioms residual_extension_8_41
end Erdos151.Order67.ResidualAtlas
