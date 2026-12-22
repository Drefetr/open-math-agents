import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat108_0 : Array Nat := #[2137, 3345, 2633, 2657, 2137, 3345, 2633, 250, 2201, 3345, 2697, 2721, 2201, 3345, 2697, 250, 2137, 3345, 2633, 2657, 2137, 3345, 2633, 250, 2329, 3345, 3361, 3361, 2329, 3345, 2394, 67]
private theorem r108_0 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat108_0 (by decide +kernel)
private def dat108_32 : Array Nat := #[2137, 2657, 2633, 2657, 2137, 2266, 2633, 250, 2201, 2721, 2697, 2721, 2201, 2266, 2697, 67, 2137, 2657, 2633, 2657, 2137, 2266, 2633, 67, 2496, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r108_32 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat108_32 (by decide +kernel)
private def dat108_64 : Array Nat := #[2137, 3345, 3361, 3361, 2137, 3345, 730, 250, 2201, 3345, 3361, 3361, 2201, 3345, 730, 67, 2137, 3345, 3361, 3361, 2137, 3345, 730, 67, 2329, 3345, 3361, 67, 2329, 67, 67, 67]
private theorem r108_64 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat108_64 (by decide +kernel)
private def dat108_96 : Array Nat := #[2137, 3410, 730, 730, 2137, 2266, 730, 67, 2201, 3474, 730, 67, 2201, 67, 67, 67, 2137, 3410, 730, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r108_96 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat108_96 (by decide +kernel)
private def dat108_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r108_128 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat108_128 (by decide +kernel)
private def dat108_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r108_160 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat108_160 (by decide +kernel)
private def dat108_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r108_192 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat108_192 (by decide +kernel)
private def dat108_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r108_224 : insertionInterval 8 (reps8[108]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat108_224 (by decide +kernel)
private theorem p108 : familyInterval 8 reps8 reps9 108 109 := singleton_family (join_interval (join_interval (join_interval r108_0 r108_32) (join_interval r108_64 r108_96)) (join_interval (join_interval r108_128 r108_160) (join_interval r108_192 r108_224)))
theorem residual_extension_8_108 : familyInterval 8 reps8 reps9 108 109 := p108
#print axioms residual_extension_8_108
end Erdos151.Order67.ResidualAtlas
