import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat149_0 : Array Nat := #[2137, 2385, 2217, 2721, 2137, 2385, 2249, 1842, 3097, 2833, 2217, 2721, 3097, 2833, 1146, 1146, 2137, 2385, 3113, 2849, 2137, 2385, 1210, 1210, 3097, 2833, 3113, 2849, 3097, 2833, 250, 67]
private theorem r149_0 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat149_0 (by decide +kernel)
private def dat149_32 : Array Nat := #[2137, 2721, 2217, 2721, 2137, 1370, 2249, 1338, 3097, 2721, 2217, 2721, 3097, 1370, 1146, 67, 2137, 1370, 3113, 474, 2137, 1370, 1210, 67, 3097, 1370, 3113, 67, 3097, 67, 67, 67]
private theorem r149_32 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat149_32 (by decide +kernel)
private def dat149_64 : Array Nat := #[2137, 2385, 2217, 1706, 2137, 2385, 2249, 1594, 3097, 3162, 2217, 1706, 3097, 3162, 1146, 67, 2137, 2385, 3113, 730, 2137, 2385, 1210, 67, 3097, 3162, 3113, 67, 3097, 67, 67, 67]
private theorem r149_64 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat149_64 (by decide +kernel)
private def dat149_96 : Array Nat := #[2137, 858, 2217, 858, 2137, 858, 2249, 67, 3097, 858, 2217, 67, 3097, 67, 67, 67, 2137, 858, 3113, 67, 2137, 67, 67, 67, 3097, 67, 67, 67, 67, 67, 67, 67]
private theorem r149_96 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat149_96 (by decide +kernel)
private def dat149_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r149_128 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat149_128 (by decide +kernel)
private def dat149_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r149_160 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat149_160 (by decide +kernel)
private def dat149_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r149_192 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat149_192 (by decide +kernel)
private def dat149_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r149_224 : insertionInterval 8 (reps8[149]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat149_224 (by decide +kernel)
private theorem p149 : familyInterval 8 reps8 reps9 149 150 := singleton_family (join_interval (join_interval (join_interval r149_0 r149_32) (join_interval r149_64 r149_96)) (join_interval (join_interval r149_128 r149_160) (join_interval r149_192 r149_224)))
theorem residual_extension_8_149 : familyInterval 8 reps8 reps9 149 150 := p149
#print axioms residual_extension_8_149
end Erdos151.Order67.ResidualAtlas
