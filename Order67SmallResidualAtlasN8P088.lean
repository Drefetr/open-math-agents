import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat88_0 : Array Nat := #[2105, 2641, 2217, 3233, 2137, 2641, 2881, 2881, 2105, 3233, 2217, 3233, 3457, 3457, 3457, 3457, 2105, 2641, 2881, 2881, 2137, 2641, 2881, 2881, 2105, 2532279750460427767689364, 2650, 1865411117331359748827164, 2650, 2510013529614841726642204, 250, 67]
private theorem r88_0 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat88_0 (by decide +kernel)
private def dat88_32 : Array Nat := #[2105, 2641, 2217, 3233, 2137, 2641, 2650, 858, 2105, 3233, 2217, 3233, 2650, 2650, 2650, 67, 2105, 2641, 2650, 858, 2137, 2641, 2650, 67, 2105, 2650, 2650, 67, 2650, 67, 67, 67]
private theorem r88_32 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat88_32 (by decide +kernel)
private def dat88_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_64 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat88_64 (by decide +kernel)
private def dat88_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_96 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat88_96 (by decide +kernel)
private def dat88_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r88_128 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat88_128 (by decide +kernel)
private def dat88_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r88_160 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat88_160 (by decide +kernel)
private def dat88_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_192 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat88_192 (by decide +kernel)
private def dat88_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_224 : insertionInterval 8 (reps8[88]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat88_224 (by decide +kernel)
private theorem p88 : familyInterval 8 reps8 reps9 88 89 := singleton_family (join_interval (join_interval (join_interval r88_0 r88_32) (join_interval r88_64 r88_96)) (join_interval (join_interval r88_128 r88_160) (join_interval r88_192 r88_224)))
theorem residual_extension_8_88 : familyInterval 8 reps8 reps9 88 89 := p88
#print axioms residual_extension_8_88
end Erdos151.Order67.ResidualAtlas
