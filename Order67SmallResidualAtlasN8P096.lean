import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat96_0 : Array Nat := #[2105, 2609, 2345, 3361, 2201, 2705, 2249, 2753, 2105, 2609, 2345, 3361, 2201, 2705, 634, 634, 2105, 2609, 2345, 3361, 2377, 3393, 2377, 3393, 2105, 2609, 2345, 3361, 698, 698, 250, 67]
private theorem r96_0 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat96_0 (by decide +kernel)
private def dat96_32 : Array Nat := #[2105, 2609, 2249, 2753, 2201, 2705, 2249, 2753, 2105, 2609, 1338, 1338, 2201, 2705, 378, 67, 2105, 2609, 1338, 1338, 698, 698, 442, 67, 2105, 2609, 1338, 67, 698, 67, 67, 67]
private theorem r96_32 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat96_32 (by decide +kernel)
private def dat96_64 : Array Nat := #[2105, 3121, 2345, 3361, 2201, 3393, 2249, 3393, 2105, 3121, 2345, 3361, 2201, 3130, 634, 67, 2105, 3121, 2345, 3361, 2377, 3393, 2377, 67, 2105, 3121, 2345, 67, 698, 67, 67, 67]
private theorem r96_64 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat96_64 (by decide +kernel)
private def dat96_96 : Array Nat := #[2105, 3121, 2249, 826, 2201, 3402, 2249, 67, 2105, 3121, 826, 67, 2201, 67, 67, 67, 2105, 3121, 826, 67, 698, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r96_96 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat96_96 (by decide +kernel)
private def dat96_128 : Array Nat := #[2105, 2609, 2345, 2753, 2201, 2705, 2249, 2753, 2105, 2609, 2345, 2618, 2201, 2705, 634, 67, 2105, 2609, 2345, 2762, 2377, 698, 2377, 67, 2105, 2609, 2345, 67, 698, 67, 67, 67]
private theorem r96_128 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat96_128 (by decide +kernel)
private def dat96_160 : Array Nat := #[2105, 2609, 2249, 2753, 2201, 2705, 2249, 67, 2105, 2609, 1338, 67, 2201, 67, 67, 67, 2105, 2609, 1338, 67, 698, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r96_160 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat96_160 (by decide +kernel)
private def dat96_192 : Array Nat := #[2105, 3592, 2345, 3592, 2201, 3592, 2249, 67, 2105, 3592, 2345, 67, 2201, 67, 67, 67, 2105, 3592, 2345, 67, 2377, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r96_192 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat96_192 (by decide +kernel)
private def dat96_224 : Array Nat := #[2105, 3592, 2249, 67, 2201, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r96_224 : insertionInterval 8 (reps8[96]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat96_224 (by decide +kernel)
private theorem p96 : familyInterval 8 reps8 reps9 96 97 := singleton_family (join_interval (join_interval (join_interval r96_0 r96_32) (join_interval r96_64 r96_96)) (join_interval (join_interval r96_128 r96_160) (join_interval r96_192 r96_224)))
theorem residual_extension_8_96 : familyInterval 8 reps8 reps9 96 97 := p96
#print axioms residual_extension_8_96
end Erdos151.Order67.ResidualAtlas
