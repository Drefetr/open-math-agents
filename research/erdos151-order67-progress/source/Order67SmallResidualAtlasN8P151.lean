import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat151_0 : Array Nat := #[2137, 2385, 2217, 2465, 2137, 2385, 2249, 2497, 2585, 2465, 2217, 2465, 2585, 746, 634, 634, 2137, 2385, 2601, 730, 2137, 2385, 698, 698, 2585, 2548652964109176540266628, 2601, 730, 2585, 746, 250, 67]
private theorem r151_0 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat151_0 (by decide +kernel)
private def dat151_32 : Array Nat := #[2137, 858, 2217, 858, 2137, 858, 2249, 826, 2585, 858, 2217, 858, 2585, 858, 634, 67, 2137, 858, 2601, 474, 2137, 858, 698, 67, 2585, 858, 2601, 67, 2585, 67, 67, 67]
private theorem r151_32 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat151_32 (by decide +kernel)
private def dat151_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_64 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat151_64 (by decide +kernel)
private def dat151_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_96 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat151_96 (by decide +kernel)
private def dat151_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r151_128 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat151_128 (by decide +kernel)
private def dat151_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r151_160 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat151_160 (by decide +kernel)
private def dat151_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_192 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat151_192 (by decide +kernel)
private def dat151_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r151_224 : insertionInterval 8 (reps8[151]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat151_224 (by decide +kernel)
private theorem p151 : familyInterval 8 reps8 reps9 151 152 := singleton_family (join_interval (join_interval (join_interval r151_0 r151_32) (join_interval r151_64 r151_96)) (join_interval (join_interval r151_128 r151_160) (join_interval r151_192 r151_224)))
theorem residual_extension_8_151 : familyInterval 8 reps8 reps9 151 152 := p151
#print axioms residual_extension_8_151
end Erdos151.Order67.ResidualAtlas
