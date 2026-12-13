import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat127_0 : Array Nat := #[2105, 2353, 2217, 2465, 2137, 2385, 3145, 4309217935836456026843364, 2105, 2353, 2217, 2465, 3209, 378, 3209, 378, 2105, 2353, 3145, 442, 2137, 2385, 3145, 442, 2105, 2353, 442, 442, 378, 378, 250, 67]
private theorem r127_0 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat127_0 (by decide +kernel)
private def dat127_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2641, 3145, 3658, 2105, 2609, 2217, 2721, 3209, 378, 3209, 67, 2105, 2609, 3145, 442, 2137, 2641, 3145, 67, 2105, 2609, 442, 67, 378, 67, 67, 67]
private theorem r127_32 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat127_32 (by decide +kernel)
private def dat127_64 : Array Nat := #[2105, 2353, 2217, 2465, 2137, 2385, 3145, 3402, 2105, 2353, 2217, 2465, 3209, 378, 3209, 67, 2105, 2353, 3145, 442, 2137, 2385, 3145, 67, 2105, 2353, 442, 67, 378, 67, 67, 67]
private theorem r127_64 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat127_64 (by decide +kernel)
private def dat127_96 : Array Nat := #[2105, 2824, 2217, 2824, 2137, 2824, 3145, 67, 2105, 2824, 2217, 67, 3209, 67, 67, 67, 2105, 2824, 3145, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r127_96 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat127_96 (by decide +kernel)
private def dat127_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r127_128 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat127_128 (by decide +kernel)
private def dat127_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r127_160 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat127_160 (by decide +kernel)
private def dat127_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r127_192 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat127_192 (by decide +kernel)
private def dat127_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r127_224 : insertionInterval 8 (reps8[127]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat127_224 (by decide +kernel)
private theorem p127 : familyInterval 8 reps8 reps9 127 128 := singleton_family (join_interval (join_interval (join_interval r127_0 r127_32) (join_interval r127_64 r127_96)) (join_interval (join_interval r127_128 r127_160) (join_interval r127_192 r127_224)))
theorem residual_extension_8_127 : familyInterval 8 reps8 reps9 127 128 := p127
#print axioms residual_extension_8_127
end Erdos151.Order67.ResidualAtlas
