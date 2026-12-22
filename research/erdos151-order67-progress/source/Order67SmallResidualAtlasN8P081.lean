import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat81_0 : Array Nat := #[2153, 2161, 2153, 250, 2697, 3153, 2697, 250, 2601, 3217, 2601, 250, 2697, 3217, 2697, 250, 2153, 2161, 2153, 250, 2825, 3153, 2825, 250, 2601, 3345, 2601, 250, 2825, 3345, 2825, 67]
private theorem r81_0 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat81_0 (by decide +kernel)
private def dat81_32 : Array Nat := #[2153, 2161, 2153, 250, 2697, 3153, 2697, 250, 2601, 3217, 2601, 250, 2697, 3217, 2697, 67, 2153, 2161, 2153, 250, 3153, 3153, 2464, 67, 2601, 2496, 2601, 67, 2464, 67, 67, 67]
private theorem r81_32 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat81_32 (by decide +kernel)
private def dat81_64 : Array Nat := #[2153, 2161, 2153, 250, 3153, 3153, 2954, 250, 3217, 3217, 746, 250, 3217, 3217, 746, 67, 2153, 2161, 2153, 250, 3153, 3153, 2410, 67, 3345, 3345, 746, 67, 3345, 67, 67, 67]
private theorem r81_64 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat81_64 (by decide +kernel)
private def dat81_96 : Array Nat := #[2153, 2161, 2153, 250, 3153, 3153, 2282, 67, 3217, 3217, 746, 67, 3217, 67, 67, 67, 2153, 2161, 2153, 67, 3153, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r81_96 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat81_96 (by decide +kernel)
private def dat81_128 : Array Nat := #[2153, 2161, 2153, 250, 2697, 1258, 2697, 250, 2601, 2730, 2601, 250, 2697, 1258, 2697, 67, 2153, 2161, 2153, 250, 2825, 1258, 2825, 67, 2601, 2410, 2601, 67, 2825, 67, 67, 67]
private theorem r81_128 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat81_128 (by decide +kernel)
private def dat81_160 : Array Nat := #[2153, 2161, 2153, 250, 2697, 1258, 2697, 67, 2601, 2282, 2601, 67, 2697, 67, 67, 67, 2153, 2161, 2153, 67, 2464, 67, 67, 67, 2601, 67, 67, 67, 67, 67, 67, 67]
private theorem r81_160 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat81_160 (by decide +kernel)
private def dat81_192 : Array Nat := #[2153, 2161, 2153, 250, 2282, 1258, 2282, 67, 746, 746, 746, 67, 746, 67, 67, 67, 2153, 2161, 2153, 67, 2410, 67, 67, 67, 746, 67, 67, 67, 67, 67, 67, 67]
private theorem r81_192 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat81_192 (by decide +kernel)
private def dat81_224 : Array Nat := #[2153, 2161, 2153, 67, 2282, 67, 67, 67, 746, 67, 67, 67, 67, 67, 67, 67, 2153, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r81_224 : insertionInterval 8 (reps8[81]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat81_224 (by decide +kernel)
private theorem p81 : familyInterval 8 reps8 reps9 81 82 := singleton_family (join_interval (join_interval (join_interval r81_0 r81_32) (join_interval r81_64 r81_96)) (join_interval (join_interval r81_128 r81_160) (join_interval r81_192 r81_224)))
theorem residual_extension_8_81 : familyInterval 8 reps8 reps9 81 82 := p81
#print axioms residual_extension_8_81
end Erdos151.Order67.ResidualAtlas
