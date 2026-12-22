import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat79_0 : Array Nat := #[2217, 2353, 2217, 2465, 2249, 2385, 2249, 2497, 2217, 2353, 2217, 2465, 3593, 3601, 3593, 1594, 3593, 2353, 3593, 250, 3593, 2385, 3593, 250, 3593, 2353, 3593, 250, 3593, 3601, 3593, 67]
private theorem r79_0 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat79_0 (by decide +kernel)
private def dat79_32 : Array Nat := #[2217, 3601, 2217, 378, 2249, 3601, 2249, 378, 2217, 3601, 2217, 378, 3593, 3601, 3593, 67, 3593, 3601, 3593, 250, 3593, 3601, 3593, 67, 3593, 3601, 3593, 67, 3593, 67, 67, 67]
private theorem r79_32 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat79_32 (by decide +kernel)
private def dat79_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r79_64 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat79_64 (by decide +kernel)
private def dat79_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r79_96 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat79_96 (by decide +kernel)
private def dat79_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r79_128 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat79_128 (by decide +kernel)
private def dat79_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r79_160 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat79_160 (by decide +kernel)
private def dat79_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r79_192 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat79_192 (by decide +kernel)
private def dat79_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r79_224 : insertionInterval 8 (reps8[79]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat79_224 (by decide +kernel)
private theorem p79 : familyInterval 8 reps8 reps9 79 80 := singleton_family (join_interval (join_interval (join_interval r79_0 r79_32) (join_interval r79_64 r79_96)) (join_interval (join_interval r79_128 r79_160) (join_interval r79_192 r79_224)))
theorem residual_extension_8_79 : familyInterval 8 reps8 reps9 79 80 := p79
#print axioms residual_extension_8_79
end Erdos151.Order67.ResidualAtlas
