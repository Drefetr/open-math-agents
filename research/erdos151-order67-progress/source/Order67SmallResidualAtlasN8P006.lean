import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat6_0 : Array Nat := #[2217, 2225, 2217, 2666, 2377, 2385, 2377, 2890, 2217, 2225, 2217, 2730, 3217, 3217, 2730, 2730, 2601, 2385, 2601, 2666, 2377, 2385, 2377, 2890, 2601, 3345, 2601, 250, 3345, 3345, 746, 67]
private theorem r6_0 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat6_0 (by decide +kernel)
private def dat6_32 : Array Nat := #[2217, 2225, 2217, 2666, 2633, 3217, 2633, 378, 2217, 2225, 2217, 2730, 3217, 3217, 874, 67, 2601, 3250, 2601, 2666, 2633, 874, 2633, 67, 2601, 746, 2601, 67, 490, 67, 67, 67]
private theorem r6_32 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat6_32 (by decide +kernel)
private def dat6_64 : Array Nat := #[2217, 2225, 2217, 634, 2377, 2385, 2377, 634, 2217, 2225, 2217, 634, 3217, 3217, 2730, 67, 2377, 2385, 2377, 634, 2377, 2385, 2377, 67, 3345, 3345, 746, 67, 3345, 67, 67, 67]
private theorem r6_64 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat6_64 (by decide +kernel)
private def dat6_96 : Array Nat := #[2217, 2225, 2217, 634, 3217, 3217, 874, 67, 2217, 2225, 2217, 67, 3217, 67, 67, 67, 2944, 2944, 2944, 67, 2944, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67]
private theorem r6_96 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat6_96 (by decide +kernel)
private def dat6_128 : Array Nat := #[2217, 2225, 2217, 1210, 2377, 2385, 2377, 1210, 2217, 2225, 2217, 1210, 3168, 3168, 3168, 67, 2601, 2385, 2601, 1210, 2377, 2385, 2377, 67, 2601, 746, 2601, 67, 3168, 67, 67, 67]
private theorem r6_128 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat6_128 (by decide +kernel)
private def dat6_160 : Array Nat := #[2217, 2225, 2217, 1210, 2633, 874, 2633, 67, 2217, 2225, 2217, 67, 3168, 67, 67, 67, 2601, 2666, 2601, 67, 2633, 67, 67, 67, 2601, 67, 67, 67, 67, 67, 67, 67]
private theorem r6_160 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat6_160 (by decide +kernel)
private def dat6_192 : Array Nat := #[2217, 2225, 2217, 634, 2377, 2385, 2377, 67, 2217, 2225, 2217, 67, 3168, 67, 67, 67, 2377, 2385, 2377, 67, 2377, 67, 67, 67, 746, 67, 67, 67, 67, 67, 67, 67]
private theorem r6_192 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat6_192 (by decide +kernel)
private def dat6_224 : Array Nat := #[2217, 2225, 2217, 67, 874, 67, 67, 67, 2217, 67, 67, 67, 67, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r6_224 : insertionInterval 8 (reps8[6]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat6_224 (by decide +kernel)
private theorem p6 : familyInterval 8 reps8 reps9 6 7 := singleton_family (join_interval (join_interval (join_interval r6_0 r6_32) (join_interval r6_64 r6_96)) (join_interval (join_interval r6_128 r6_160) (join_interval r6_192 r6_224)))
theorem residual_extension_8_6 : familyInterval 8 reps8 reps9 6 7 := p6
#print axioms residual_extension_8_6
end Erdos151.Order67.ResidualAtlas
