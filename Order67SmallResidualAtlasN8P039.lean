import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat39_0 : Array Nat := #[2105, 2609, 2217, 2978, 2137, 3153, 2377, 3522, 2105, 2609, 2217, 2978, 2441, 3601, 2441, 490, 2105, 2609, 2377, 1714, 2137, 3153, 2377, 1714, 2105, 2609, 2474, 1714, 3601, 3601, 250, 67]
private theorem r39_0 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat39_0 (by decide +kernel)
private def dat39_32 : Array Nat := #[2105, 2609, 2217, 3634, 2137, 3153, 2506, 3634, 2105, 2609, 2217, 3634, 3601, 3601, 378, 67, 2105, 2609, 442, 442, 2137, 3153, 442, 67, 2105, 2609, 442, 67, 3601, 67, 67, 67]
private theorem r39_32 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat39_32 (by decide +kernel)
private def dat39_64 : Array Nat := #[2105, 3153, 2217, 938, 2137, 3153, 2377, 938, 2105, 938, 2217, 938, 2441, 634, 2441, 67, 2105, 3153, 2377, 698, 2137, 3153, 2377, 67, 2105, 2752, 2752, 67, 2752, 67, 67, 67]
private theorem r39_64 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat39_64 (by decide +kernel)
private def dat39_96 : Array Nat := #[2105, 3153, 2217, 826, 2137, 3153, 2506, 67, 2105, 938, 2217, 67, 490, 67, 67, 67, 2105, 3153, 442, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r39_96 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat39_96 (by decide +kernel)
private def dat39_128 : Array Nat := #[2105, 2609, 2217, 2474, 2137, 2474, 2377, 2474, 2105, 2609, 2217, 2474, 2441, 1146, 2441, 67, 2105, 2609, 2377, 1210, 2137, 1482, 2377, 67, 2105, 2609, 2474, 67, 490, 67, 67, 67]
private theorem r39_128 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat39_128 (by decide +kernel)
private def dat39_160 : Array Nat := #[2105, 2609, 2217, 1370, 2137, 3360, 3360, 67, 2105, 2609, 2217, 67, 3360, 67, 67, 67, 2105, 2609, 442, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r39_160 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat39_160 (by decide +kernel)
private def dat39_192 : Array Nat := #[2105, 1594, 2217, 1594, 2137, 1594, 2377, 67, 2105, 1594, 2217, 67, 2441, 67, 67, 67, 2105, 1594, 2377, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r39_192 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat39_192 (by decide +kernel)
private def dat39_224 : Array Nat := #[2105, 1594, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r39_224 : insertionInterval 8 (reps8[39]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat39_224 (by decide +kernel)
private theorem p39 : familyInterval 8 reps8 reps9 39 40 := singleton_family (join_interval (join_interval (join_interval r39_0 r39_32) (join_interval r39_64 r39_96)) (join_interval (join_interval r39_128 r39_160) (join_interval r39_192 r39_224)))
theorem residual_extension_8_39 : familyInterval 8 reps8 reps9 39 40 := p39
#print axioms residual_extension_8_39
end Erdos151.Order67.ResidualAtlas
