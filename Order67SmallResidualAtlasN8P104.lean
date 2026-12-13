import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat104_0 : Array Nat := #[2105, 2353, 2217, 2465, 2137, 3153, 2249, 4470028868459805415182492, 2105, 2353, 2217, 2465, 3345, 3345, 250, 250, 2105, 2353, 2601, 3666, 2137, 3153, 2633, 3666, 2105, 2353, 2601, 4548259773833157921509484, 3345, 3345, 250, 67]
private theorem r104_0 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat104_0 (by decide +kernel)
private def dat104_32 : Array Nat := #[2105, 3153, 2217, 442, 2137, 3153, 2249, 442, 2105, 442, 2217, 442, 250, 250, 250, 67, 2105, 3153, 2601, 442, 2137, 3153, 2633, 67, 2105, 442, 2601, 67, 250, 67, 67, 67]
private theorem r104_32 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat104_32 (by decide +kernel)
private def dat104_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r104_64 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat104_64 (by decide +kernel)
private def dat104_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r104_96 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat104_96 (by decide +kernel)
private def dat104_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r104_128 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat104_128 (by decide +kernel)
private def dat104_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r104_160 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat104_160 (by decide +kernel)
private def dat104_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r104_192 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat104_192 (by decide +kernel)
private def dat104_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r104_224 : insertionInterval 8 (reps8[104]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat104_224 (by decide +kernel)
private theorem p104 : familyInterval 8 reps8 reps9 104 105 := singleton_family (join_interval (join_interval (join_interval r104_0 r104_32) (join_interval r104_64 r104_96)) (join_interval (join_interval r104_128 r104_160) (join_interval r104_192 r104_224)))
theorem residual_extension_8_104 : familyInterval 8 reps8 reps9 104 105 := p104
#print axioms residual_extension_8_104
end Erdos151.Order67.ResidualAtlas
