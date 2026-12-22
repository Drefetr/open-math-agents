import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat113_0 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2641, 2377, 1488763690620979670778012, 2105, 2609, 2217, 2721, 3097, 2083499937604659485638860, 2441, 5107590605047217389142140, 2105, 2609, 2377, 250, 2137, 2641, 2377, 250, 2105, 2609, 3337, 250, 3097, 4992605701410977892827356, 3337, 67]
private theorem r113_0 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat113_0 (by decide +kernel)
private def dat113_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2641, 378, 378, 2105, 2609, 2217, 2721, 3097, 490, 378, 67, 2105, 2609, 250, 250, 2137, 2641, 250, 67, 2105, 2609, 250, 67, 3097, 67, 67, 67]
private theorem r113_32 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat113_32 (by decide +kernel)
private def dat113_64 : Array Nat := #[2105, 634, 2217, 634, 2137, 634, 2377, 634, 2105, 634, 2217, 634, 3097, 634, 2441, 67, 2105, 634, 2377, 250, 2137, 634, 2377, 67, 2105, 634, 3337, 67, 3097, 67, 67, 67]
private theorem r113_64 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat113_64 (by decide +kernel)
private def dat113_96 : Array Nat := #[2105, 634, 2217, 634, 2137, 634, 378, 67, 2105, 634, 2217, 67, 3097, 67, 67, 67, 2105, 634, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r113_96 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat113_96 (by decide +kernel)
private def dat113_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r113_128 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat113_128 (by decide +kernel)
private def dat113_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r113_160 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat113_160 (by decide +kernel)
private def dat113_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r113_192 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat113_192 (by decide +kernel)
private def dat113_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r113_224 : insertionInterval 8 (reps8[113]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat113_224 (by decide +kernel)
private theorem p113 : familyInterval 8 reps8 reps9 113 114 := singleton_family (join_interval (join_interval (join_interval r113_0 r113_32) (join_interval r113_64 r113_96)) (join_interval (join_interval r113_128 r113_160) (join_interval r113_192 r113_224)))
theorem residual_extension_8_113 : familyInterval 8 reps8 reps9 113 114 := p113
#print axioms residual_extension_8_113
end Erdos151.Order67.ResidualAtlas
