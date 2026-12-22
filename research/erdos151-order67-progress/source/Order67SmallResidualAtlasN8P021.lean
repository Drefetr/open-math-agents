import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat21_0 : Array Nat := #[2105, 2385, 2217, 2721, 2137, 2385, 3393, 3393, 2105, 2721, 2217, 2721, 2234, 3410, 2730, 3970, 2105, 2385, 3393, 3393, 2137, 2385, 3393, 3393, 2105, 474, 474, 474, 250, 250, 250, 67]
private theorem r21_0 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat21_0 (by decide +kernel)
private def dat21_32 : Array Nat := #[2105, 2721, 2217, 2721, 2137, 442, 442, 442, 2105, 2721, 2217, 2721, 378, 378, 378, 67, 2105, 3410, 2730, 2730, 2137, 442, 442, 67, 2105, 2234, 474, 67, 250, 67, 67, 67]
private theorem r21_32 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat21_32 (by decide +kernel)
private def dat21_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_64 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat21_64 (by decide +kernel)
private def dat21_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_96 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat21_96 (by decide +kernel)
private def dat21_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r21_128 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat21_128 (by decide +kernel)
private def dat21_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r21_160 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat21_160 (by decide +kernel)
private def dat21_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_192 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat21_192 (by decide +kernel)
private def dat21_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r21_224 : insertionInterval 8 (reps8[21]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat21_224 (by decide +kernel)
private theorem p21 : familyInterval 8 reps8 reps9 21 22 := singleton_family (join_interval (join_interval (join_interval r21_0 r21_32) (join_interval r21_64 r21_96)) (join_interval (join_interval r21_128 r21_160) (join_interval r21_192 r21_224)))
theorem residual_extension_8_21 : familyInterval 8 reps8 reps9 21 22 := p21
#print axioms residual_extension_8_21
end Erdos151.Order67.ResidualAtlas
