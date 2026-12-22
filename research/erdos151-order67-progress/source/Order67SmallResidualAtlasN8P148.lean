import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat148_0 : Array Nat := #[2137, 2449, 2153, 2657, 2137, 2449, 2945, 2945, 2201, 2449, 3113, 2849, 2201, 2449, 2945, 2945, 2137, 2657, 2153, 2657, 2137, 2514, 250, 250, 3097, 2849, 3113, 2849, 3097, 3474, 250, 67]
private theorem r148_0 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat148_0 (by decide +kernel)
private def dat148_32 : Array Nat := #[2137, 2657, 2153, 2657, 2137, 474, 1146, 378, 2201, 474, 3113, 474, 2201, 474, 1146, 67, 2137, 2657, 2153, 2657, 2137, 474, 250, 67, 3097, 474, 3113, 67, 3097, 67, 67, 67]
private theorem r148_32 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat148_32 (by decide +kernel)
private def dat148_64 : Array Nat := #[2137, 2449, 2153, 730, 2137, 2449, 1146, 634, 2201, 2449, 3113, 730, 2201, 2449, 1146, 67, 2137, 3162, 2153, 730, 2137, 2266, 250, 67, 3097, 3162, 3113, 67, 3097, 67, 67, 67]
private theorem r148_64 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat148_64 (by decide +kernel)
private def dat148_96 : Array Nat := #[2137, 474, 2153, 474, 2137, 474, 1146, 67, 2201, 474, 3113, 67, 2201, 67, 67, 67, 2137, 474, 2153, 67, 2137, 67, 67, 67, 3097, 67, 67, 67, 67, 67, 67, 67]
private theorem r148_96 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat148_96 (by decide +kernel)
private def dat148_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r148_128 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat148_128 (by decide +kernel)
private def dat148_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r148_160 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat148_160 (by decide +kernel)
private def dat148_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r148_192 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat148_192 (by decide +kernel)
private def dat148_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r148_224 : insertionInterval 8 (reps8[148]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat148_224 (by decide +kernel)
private theorem p148 : familyInterval 8 reps8 reps9 148 149 := singleton_family (join_interval (join_interval (join_interval r148_0 r148_32) (join_interval r148_64 r148_96)) (join_interval (join_interval r148_128 r148_160) (join_interval r148_192 r148_224)))
theorem residual_extension_8_148 : familyInterval 8 reps8 reps9 148 149 := p148
#print axioms residual_extension_8_148
end Erdos151.Order67.ResidualAtlas
