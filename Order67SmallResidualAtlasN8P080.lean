import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat80_0 : Array Nat := #[2105, 2353, 2217, 3233, 2137, 2385, 2249, 3265, 2105, 2353, 2217, 3233, 2585, 2833, 2697, 4874396741169797482131684, 2105, 2353, 3361, 3361, 2137, 2385, 3393, 3393, 2105, 2353, 3361, 3361, 2585, 2833, 250, 67]
private theorem r80_0 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat80_0 (by decide +kernel)
private def dat80_32 : Array Nat := #[2105, 3233, 2217, 3233, 2137, 3265, 2249, 3265, 2105, 3233, 2217, 3233, 2585, 378, 2697, 67, 2105, 378, 250, 250, 2137, 378, 250, 67, 2105, 378, 250, 67, 2585, 67, 67, 67]
private theorem r80_32 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat80_32 (by decide +kernel)
private def dat80_64 : Array Nat := #[2105, 2353, 2217, 3233, 2137, 2385, 2249, 3265, 2105, 2353, 2217, 3233, 2656, 2656, 2656, 67, 2105, 2353, 3361, 3361, 2137, 2385, 3393, 67, 2105, 2353, 3361, 67, 2656, 67, 67, 67]
private theorem r80_64 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat80_64 (by decide +kernel)
private def dat80_96 : Array Nat := #[2105, 3233, 2217, 3233, 2137, 3265, 2249, 67, 2105, 3233, 2217, 67, 2656, 67, 67, 67, 2105, 378, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r80_96 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat80_96 (by decide +kernel)
private def dat80_128 : Array Nat := #[2105, 2353, 2217, 1146, 2137, 2385, 2249, 1146, 2105, 2353, 2217, 1146, 2585, 2833, 2697, 67, 2105, 2353, 250, 250, 2137, 2385, 250, 67, 2105, 2353, 250, 67, 2585, 67, 67, 67]
private theorem r80_128 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat80_128 (by decide +kernel)
private def dat80_160 : Array Nat := #[2105, 378, 2217, 378, 2137, 378, 2249, 67, 2105, 378, 2217, 67, 2585, 67, 67, 67, 2105, 378, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r80_160 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat80_160 (by decide +kernel)
private def dat80_192 : Array Nat := #[2105, 2353, 2217, 1146, 2137, 2385, 2249, 67, 2105, 2353, 2217, 67, 2656, 67, 67, 67, 2105, 2353, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r80_192 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat80_192 (by decide +kernel)
private def dat80_224 : Array Nat := #[2105, 378, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r80_224 : insertionInterval 8 (reps8[80]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat80_224 (by decide +kernel)
private theorem p80 : familyInterval 8 reps8 reps9 80 81 := singleton_family (join_interval (join_interval (join_interval r80_0 r80_32) (join_interval r80_64 r80_96)) (join_interval (join_interval r80_128 r80_160) (join_interval r80_192 r80_224)))
theorem residual_extension_8_80 : familyInterval 8 reps8 reps9 80 81 := p80
#print axioms residual_extension_8_80
end Erdos151.Order67.ResidualAtlas
