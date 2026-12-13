import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat54_0 : Array Nat := #[2201, 2257, 2217, 3617, 2201, 2257, 3649, 3649, 2201, 3617, 2217, 3617, 2201, 474, 442, 250, 2329, 2385, 2345, 3617, 2329, 2385, 3649, 3649, 2329, 3617, 2345, 3617, 2329, 474, 442, 67]
private theorem r54_0 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat54_0 (by decide +kernel)
private def dat54_32 : Array Nat := #[2201, 2257, 2217, 3617, 2201, 2257, 3649, 3649, 2201, 3617, 2217, 3617, 2201, 474, 442, 67, 2601, 3153, 2601, 3617, 3153, 3153, 3649, 67, 2601, 3617, 2601, 67, 2730, 67, 67, 67]
private theorem r54_32 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat54_32 (by decide +kernel)
private def dat54_64 : Array Nat := #[2201, 2257, 2217, 2514, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2329, 2385, 2345, 2514, 2329, 2385, 442, 67, 2329, 474, 2345, 67, 2329, 67, 67, 67]
private theorem r54_64 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat54_64 (by decide +kernel)
private def dat54_96 : Array Nat := #[2201, 2257, 2217, 2514, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 3153, 3153, 2944, 67, 3153, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67]
private theorem r54_96 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat54_96 (by decide +kernel)
private def dat54_128 : Array Nat := #[2201, 2257, 2217, 2474, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2329, 2385, 2345, 2474, 2329, 2385, 442, 67, 2329, 474, 2345, 67, 2329, 67, 67, 67]
private theorem r54_128 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat54_128 (by decide +kernel)
private def dat54_160 : Array Nat := #[2201, 2257, 2217, 2474, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 2601, 3456, 2601, 67, 3456, 67, 67, 67, 2601, 67, 67, 67, 67, 67, 67, 67]
private theorem r54_160 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat54_160 (by decide +kernel)
private def dat54_192 : Array Nat := #[2201, 2257, 2217, 2458, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 2329, 2385, 2345, 67, 2329, 67, 67, 67, 2329, 67, 67, 67, 67, 67, 67, 67]
private theorem r54_192 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat54_192 (by decide +kernel)
private def dat54_224 : Array Nat := #[2201, 2257, 2217, 67, 2201, 67, 67, 67, 2201, 67, 67, 67, 67, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r54_224 : insertionInterval 8 (reps8[54]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat54_224 (by decide +kernel)
private theorem p54 : familyInterval 8 reps8 reps9 54 55 := singleton_family (join_interval (join_interval (join_interval r54_0 r54_32) (join_interval r54_64 r54_96)) (join_interval (join_interval r54_128 r54_160) (join_interval r54_192 r54_224)))
theorem residual_extension_8_54 : familyInterval 8 reps8 reps9 54 55 := p54
#print axioms residual_extension_8_54
end Erdos151.Order67.ResidualAtlas
