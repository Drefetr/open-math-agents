import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat46_0 : Array Nat := #[2105, 2641, 2217, 3233, 2137, 2641, 2377, 4462834779712230335348804, 2105, 3233, 2217, 3233, 2441, 378, 2441, 378, 2105, 2641, 2377, 442, 2137, 2641, 2377, 442, 2105, 3634, 442, 442, 378, 378, 250, 67]
private theorem r46_0 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat46_0 (by decide +kernel)
private def dat46_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r46_32 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat46_32 (by decide +kernel)
private def dat46_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r46_64 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat46_64 (by decide +kernel)
private def dat46_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r46_96 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat46_96 (by decide +kernel)
private def dat46_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r46_128 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat46_128 (by decide +kernel)
private def dat46_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r46_160 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat46_160 (by decide +kernel)
private def dat46_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r46_192 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat46_192 (by decide +kernel)
private def dat46_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r46_224 : insertionInterval 8 (reps8[46]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat46_224 (by decide +kernel)
private theorem p46 : familyInterval 8 reps8 reps9 46 47 := singleton_family (join_interval (join_interval (join_interval r46_0 r46_32) (join_interval r46_64 r46_96)) (join_interval (join_interval r46_128 r46_160) (join_interval r46_192 r46_224)))
theorem residual_extension_8_46 : familyInterval 8 reps8 reps9 46 47 := p46
#print axioms residual_extension_8_46
end Erdos151.Order67.ResidualAtlas
