import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat150_0 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 2825, 2881, 2201, 474, 2217, 474, 2201, 474, 2825, 250, 2329, 2385, 2601, 2657, 2329, 2385, 2825, 2881, 2329, 474, 2601, 474, 2329, 474, 2825, 67]
private theorem r150_0 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat150_0 (by decide +kernel)
private def dat150_32 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 3097, 2657, 2601, 2657, 3097, 938, 442, 67, 3097, 474, 2601, 67, 3097, 67, 67, 67]
private theorem r150_32 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat150_32 (by decide +kernel)
private def dat150_64 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 698, 698, 2201, 474, 2217, 474, 2201, 474, 698, 67, 2329, 2385, 3113, 922, 2329, 2385, 698, 67, 2329, 474, 3113, 67, 2329, 67, 67, 67]
private theorem r150_64 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat150_64 (by decide +kernel)
private def dat150_96 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 3097, 5075254500764731187429588, 3113, 67, 3097, 67, 67, 67, 3097, 67, 67, 67, 67, 67, 67, 67]
private theorem r150_96 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat150_96 (by decide +kernel)
private def dat150_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r150_128 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat150_128 (by decide +kernel)
private def dat150_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r150_160 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat150_160 (by decide +kernel)
private def dat150_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r150_192 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat150_192 (by decide +kernel)
private def dat150_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r150_224 : insertionInterval 8 (reps8[150]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat150_224 (by decide +kernel)
private theorem p150 : familyInterval 8 reps8 reps9 150 151 := singleton_family (join_interval (join_interval (join_interval r150_0 r150_32) (join_interval r150_64 r150_96)) (join_interval (join_interval r150_128 r150_160) (join_interval r150_192 r150_224)))
theorem residual_extension_8_150 : familyInterval 8 reps8 reps9 150 151 := p150
#print axioms residual_extension_8_150
end Erdos151.Order67.ResidualAtlas
