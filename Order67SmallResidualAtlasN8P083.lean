import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat83_0 : Array Nat := #[2105, 2385, 2217, 2721, 2137, 2385, 3393, 3393, 2105, 2721, 2217, 2721, 2618, 3410, 2730, 611909929877791874758684, 2105, 2385, 3393, 3393, 2137, 2385, 3393, 3393, 2105, 3410, 698, 698, 2618, 3410, 250, 67]
private theorem r83_0 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat83_0 (by decide +kernel)
private def dat83_32 : Array Nat := #[2105, 2721, 2217, 2721, 2137, 826, 2730, 826, 2105, 2721, 2217, 2721, 2618, 378, 2730, 67, 2105, 2618, 698, 698, 2137, 826, 698, 67, 2105, 2618, 698, 67, 2618, 67, 67, 67]
private theorem r83_32 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat83_32 (by decide +kernel)
private def dat83_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r83_64 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat83_64 (by decide +kernel)
private def dat83_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r83_96 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat83_96 (by decide +kernel)
private def dat83_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r83_128 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat83_128 (by decide +kernel)
private def dat83_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r83_160 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat83_160 (by decide +kernel)
private def dat83_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r83_192 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat83_192 (by decide +kernel)
private def dat83_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r83_224 : insertionInterval 8 (reps8[83]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat83_224 (by decide +kernel)
private theorem p83 : familyInterval 8 reps8 reps9 83 84 := singleton_family (join_interval (join_interval (join_interval r83_0 r83_32) (join_interval r83_64 r83_96)) (join_interval (join_interval r83_128 r83_160) (join_interval r83_192 r83_224)))
theorem residual_extension_8_83 : familyInterval 8 reps8 reps9 83 84 := p83
#print axioms residual_extension_8_83
end Erdos151.Order67.ResidualAtlas
