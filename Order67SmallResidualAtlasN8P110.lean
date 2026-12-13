import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat110_0 : Array Nat := #[2105, 3121, 2153, 2497, 2585, 3345, 2249, 2497, 2105, 3121, 2697, 634, 2585, 3345, 2697, 634, 2105, 3121, 2153, 3378, 2585, 3345, 698, 698, 2105, 3121, 634, 634, 2585, 3345, 250, 67]
private theorem r110_0 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat110_0 (by decide +kernel)
private def dat110_32 : Array Nat := #[2105, 3121, 2153, 2666, 2585, 2618, 2249, 2666, 2105, 3121, 2697, 378, 2585, 2618, 2697, 67, 2105, 3121, 2153, 2618, 2585, 2618, 698, 67, 2105, 3121, 634, 67, 2585, 67, 67, 67]
private theorem r110_32 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat110_32 (by decide +kernel)
private def dat110_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r110_64 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat110_64 (by decide +kernel)
private def dat110_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r110_96 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat110_96 (by decide +kernel)
private def dat110_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r110_128 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat110_128 (by decide +kernel)
private def dat110_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r110_160 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat110_160 (by decide +kernel)
private def dat110_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r110_192 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat110_192 (by decide +kernel)
private def dat110_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r110_224 : insertionInterval 8 (reps8[110]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat110_224 (by decide +kernel)
private theorem p110 : familyInterval 8 reps8 reps9 110 111 := singleton_family (join_interval (join_interval (join_interval r110_0 r110_32) (join_interval r110_64 r110_96)) (join_interval (join_interval r110_128 r110_160) (join_interval r110_192 r110_224)))
theorem residual_extension_8_110 : familyInterval 8 reps8 reps9 110 111 := p110
#print axioms residual_extension_8_110
end Erdos151.Order67.ResidualAtlas
