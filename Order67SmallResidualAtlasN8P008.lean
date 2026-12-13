import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat8_0 : Array Nat := #[2137, 2161, 2633, 2657, 2137, 250, 2633, 250, 2201, 2225, 3209, 2133082374031825051386084, 2201, 250, 3209, 250, 2137, 2161, 2633, 2657, 2137, 250, 2633, 250, 2329, 2353, 3337, 2914, 2329, 250, 3337, 67]
private theorem r8_0 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat8_0 (by decide +kernel)
private def dat8_32 : Array Nat := #[2137, 2161, 2633, 2657, 2137, 250, 2633, 250, 2201, 2225, 3209, 2786, 2201, 250, 3209, 67, 2137, 2161, 2633, 2657, 2137, 250, 2633, 67, 3593, 2496, 3593, 67, 3593, 67, 67, 67]
private theorem r8_32 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat8_32 (by decide +kernel)
private def dat8_64 : Array Nat := #[2137, 2161, 3209, 730, 2137, 250, 3209, 250, 2201, 2225, 3209, 730, 2201, 250, 3209, 67, 2137, 2161, 3337, 730, 2137, 250, 3337, 67, 2329, 2353, 3337, 67, 2329, 67, 67, 67]
private theorem r8_64 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat8_64 (by decide +kernel)
private def dat8_96 : Array Nat := #[2137, 2161, 3209, 730, 2137, 250, 3209, 67, 2201, 2225, 3209, 67, 2201, 67, 67, 67, 2137, 2161, 2944, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r8_96 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat8_96 (by decide +kernel)
private def dat8_128 : Array Nat := #[2137, 2161, 2633, 2657, 2137, 250, 2633, 250, 2201, 2225, 1242, 1242, 2201, 250, 1242, 67, 2137, 2161, 2633, 2657, 2137, 250, 2633, 67, 2329, 2353, 1242, 67, 2329, 67, 67, 67]
private theorem r8_128 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat8_128 (by decide +kernel)
private def dat8_160 : Array Nat := #[2137, 2161, 2633, 2657, 2137, 250, 2633, 67, 2201, 2225, 1242, 67, 2201, 67, 67, 67, 2137, 2161, 2633, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r8_160 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat8_160 (by decide +kernel)
private def dat8_192 : Array Nat := #[2137, 2161, 730, 730, 2137, 250, 730, 67, 2201, 2225, 730, 67, 2201, 67, 67, 67, 2137, 2161, 730, 67, 2137, 67, 67, 67, 2329, 67, 67, 67, 67, 67, 67, 67]
private theorem r8_192 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat8_192 (by decide +kernel)
private def dat8_224 : Array Nat := #[2137, 2161, 730, 67, 2137, 67, 67, 67, 2201, 67, 67, 67, 67, 67, 67, 67, 2137, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r8_224 : insertionInterval 8 (reps8[8]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat8_224 (by decide +kernel)
private theorem p8 : familyInterval 8 reps8 reps9 8 9 := singleton_family (join_interval (join_interval (join_interval r8_0 r8_32) (join_interval r8_64 r8_96)) (join_interval (join_interval r8_128 r8_160) (join_interval r8_192 r8_224)))
theorem residual_extension_8_8 : familyInterval 8 reps8 reps9 8 9 := p8
#print axioms residual_extension_8_8
end Erdos151.Order67.ResidualAtlas
