import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat17_0 : Array Nat := #[2105, 2353, 2217, 2530, 2137, 2385, 2249, 3522, 2105, 2353, 2217, 3490, 2585, 2866, 2730, 3490, 2105, 2353, 250, 250, 2137, 2385, 250, 250, 2105, 2353, 250, 250, 2585, 2866, 250, 67]
private theorem r17_0 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat17_0 (by decide +kernel)
private def dat17_32 : Array Nat := #[2105, 378, 2217, 378, 2137, 378, 2249, 378, 2105, 378, 2217, 378, 2585, 378, 2730, 67, 2105, 378, 250, 250, 2137, 378, 250, 67, 2105, 378, 250, 67, 2585, 67, 67, 67]
private theorem r17_32 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat17_32 (by decide +kernel)
private def dat17_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r17_64 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat17_64 (by decide +kernel)
private def dat17_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r17_96 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat17_96 (by decide +kernel)
private def dat17_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r17_128 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat17_128 (by decide +kernel)
private def dat17_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r17_160 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat17_160 (by decide +kernel)
private def dat17_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r17_192 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat17_192 (by decide +kernel)
private def dat17_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r17_224 : insertionInterval 8 (reps8[17]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat17_224 (by decide +kernel)
private theorem p17 : familyInterval 8 reps8 reps9 17 18 := singleton_family (join_interval (join_interval (join_interval r17_0 r17_32) (join_interval r17_64 r17_96)) (join_interval (join_interval r17_128 r17_160) (join_interval r17_192 r17_224)))
theorem residual_extension_8_17 : familyInterval 8 reps8 reps9 17 18 := p17
#print axioms residual_extension_8_17
end Erdos151.Order67.ResidualAtlas
