import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat111_0 : Array Nat := #[2137, 2641, 2153, 3361, 2137, 2641, 250, 250, 2201, 2705, 2217, 3361, 2201, 2705, 250, 250, 2137, 2641, 2153, 3361, 2137, 2641, 250, 250, 3113, 2833, 3113, 3361, 2833, 2833, 250, 67]
private theorem r111_0 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat111_0 (by decide +kernel)
private def dat111_32 : Array Nat := #[2137, 2641, 2153, 2282, 2137, 2641, 250, 250, 2201, 2705, 2217, 2282, 2201, 2705, 250, 67, 2137, 2641, 2153, 2282, 2137, 2641, 250, 67, 3113, 2496, 3113, 67, 2496, 67, 67, 67]
private theorem r111_32 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat111_32 (by decide +kernel)
private def dat111_64 : Array Nat := #[2137, 3361, 2153, 3361, 2137, 730, 250, 250, 2201, 3361, 2217, 3361, 2201, 730, 250, 67, 2137, 3361, 2153, 3361, 2137, 730, 250, 67, 3113, 3361, 3113, 67, 3178, 67, 67, 67]
private theorem r111_64 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat111_64 (by decide +kernel)
private def dat111_96 : Array Nat := #[2137, 730, 2153, 730, 2137, 730, 250, 67, 2201, 730, 2217, 67, 2201, 67, 67, 67, 2137, 730, 2153, 67, 2137, 67, 67, 67, 3113, 67, 67, 67, 67, 67, 67, 67]
private theorem r111_96 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat111_96 (by decide +kernel)
private def dat111_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r111_128 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat111_128 (by decide +kernel)
private def dat111_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r111_160 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat111_160 (by decide +kernel)
private def dat111_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r111_192 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat111_192 (by decide +kernel)
private def dat111_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r111_224 : insertionInterval 8 (reps8[111]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat111_224 (by decide +kernel)
private theorem p111 : familyInterval 8 reps8 reps9 111 112 := singleton_family (join_interval (join_interval (join_interval r111_0 r111_32) (join_interval r111_64 r111_96)) (join_interval (join_interval r111_128 r111_160) (join_interval r111_192 r111_224)))
theorem residual_extension_8_111 : familyInterval 8 reps8 reps9 111 112 := p111
#print axioms residual_extension_8_111
end Erdos151.Order67.ResidualAtlas
