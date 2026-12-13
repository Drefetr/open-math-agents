import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat82_0 : Array Nat := #[2105, 2353, 2217, 2978, 2137, 2898, 2762, 3778, 2105, 2353, 2217, 2978, 634, 634, 634, 634, 2105, 2353, 698, 698, 2137, 2898, 698, 698, 2105, 2353, 698, 698, 634, 634, 250, 67]
private theorem r82_0 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat82_0 (by decide +kernel)
private def dat82_32 : Array Nat := #[2105, 826, 2217, 826, 2137, 826, 2762, 826, 2105, 826, 2217, 826, 634, 378, 634, 67, 2105, 826, 698, 442, 2137, 826, 698, 67, 2105, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r82_32 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat82_32 (by decide +kernel)
private def dat82_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r82_64 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat82_64 (by decide +kernel)
private def dat82_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r82_96 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat82_96 (by decide +kernel)
private def dat82_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r82_128 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat82_128 (by decide +kernel)
private def dat82_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r82_160 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat82_160 (by decide +kernel)
private def dat82_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r82_192 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat82_192 (by decide +kernel)
private def dat82_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r82_224 : insertionInterval 8 (reps8[82]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat82_224 (by decide +kernel)
private theorem p82 : familyInterval 8 reps8 reps9 82 83 := singleton_family (join_interval (join_interval (join_interval r82_0 r82_32) (join_interval r82_64 r82_96)) (join_interval (join_interval r82_128 r82_160) (join_interval r82_192 r82_224)))
theorem residual_extension_8_82 : familyInterval 8 reps8 reps9 82 83 := p82
#print axioms residual_extension_8_82
end Erdos151.Order67.ResidualAtlas
