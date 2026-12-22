import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat63_0 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 442, 2217, 2225, 2217, 442, 3593, 3601, 3593, 250, 2345, 2353, 2345, 442, 2377, 2385, 2377, 442, 2345, 2353, 2345, 442, 3593, 3601, 3593, 67]
private theorem r63_0 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat63_0 (by decide +kernel)
private def dat63_32 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 442, 2217, 2225, 2217, 442, 3593, 3601, 3593, 67, 2601, 2609, 2601, 442, 3145, 3153, 3145, 67, 2601, 2609, 2601, 67, 3593, 67, 67, 67]
private theorem r63_32 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat63_32 (by decide +kernel)
private def dat63_64 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 442, 2217, 2225, 2217, 442, 490, 490, 490, 67, 2345, 2353, 2345, 442, 2377, 2385, 2377, 67, 2345, 2353, 2345, 67, 490, 67, 67, 67]
private theorem r63_64 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat63_64 (by decide +kernel)
private def dat63_96 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 67, 2217, 2225, 2217, 67, 490, 67, 67, 67, 3145, 3153, 3145, 67, 3145, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67]
private theorem r63_96 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat63_96 (by decide +kernel)
private def dat63_128 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 442, 2217, 2225, 2217, 442, 490, 490, 490, 67, 2345, 2353, 2345, 442, 2377, 2385, 2377, 67, 2345, 2353, 2345, 67, 490, 67, 67, 67]
private theorem r63_128 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat63_128 (by decide +kernel)
private def dat63_160 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 67, 2217, 2225, 2217, 67, 490, 67, 67, 67, 2601, 2609, 2601, 67, 3456, 67, 67, 67, 2601, 67, 67, 67, 67, 67, 67, 67]
private theorem r63_160 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat63_160 (by decide +kernel)
private def dat63_192 : Array Nat := #[2217, 2225, 2217, 442, 2249, 2257, 2249, 67, 2217, 2225, 2217, 67, 490, 67, 67, 67, 2345, 2353, 2345, 67, 2377, 67, 67, 67, 2345, 67, 67, 67, 67, 67, 67, 67]
private theorem r63_192 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat63_192 (by decide +kernel)
private def dat63_224 : Array Nat := #[2217, 2225, 2217, 67, 2249, 67, 67, 67, 2217, 67, 67, 67, 67, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r63_224 : insertionInterval 8 (reps8[63]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat63_224 (by decide +kernel)
private theorem p63 : familyInterval 8 reps8 reps9 63 64 := singleton_family (join_interval (join_interval (join_interval r63_0 r63_32) (join_interval r63_64 r63_96)) (join_interval (join_interval r63_128 r63_160) (join_interval r63_192 r63_224)))
theorem residual_extension_8_63 : familyInterval 8 reps8 reps9 63 64 := p63
#print axioms residual_extension_8_63
end Erdos151.Order67.ResidualAtlas
