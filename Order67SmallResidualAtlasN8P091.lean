import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat91_0 : Array Nat := #[2217, 2225, 2217, 2666, 2377, 2385, 2377, 2890, 2217, 2225, 2217, 2730, 3217, 3217, 2730, 2730, 2601, 2385, 2601, 2666, 2377, 2385, 2377, 2890, 2601, 3345, 2601, 250, 3345, 3345, 746, 67]
private theorem r91_0 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat91_0 (by decide +kernel)
private def dat91_32 : Array Nat := #[2217, 2225, 2217, 2666, 2633, 3217, 2633, 378, 2217, 2225, 2217, 2730, 3217, 3217, 874, 67, 2601, 3250, 2601, 2666, 2633, 874, 2633, 67, 2601, 746, 2601, 67, 490, 67, 67, 67]
private theorem r91_32 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat91_32 (by decide +kernel)
private def dat91_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_64 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat91_64 (by decide +kernel)
private def dat91_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_96 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat91_96 (by decide +kernel)
private def dat91_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r91_128 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat91_128 (by decide +kernel)
private def dat91_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r91_160 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat91_160 (by decide +kernel)
private def dat91_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_192 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat91_192 (by decide +kernel)
private def dat91_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_224 : insertionInterval 8 (reps8[91]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat91_224 (by decide +kernel)
private theorem p91 : familyInterval 8 reps8 reps9 91 92 := singleton_family (join_interval (join_interval (join_interval r91_0 r91_32) (join_interval r91_64 r91_96)) (join_interval (join_interval r91_128 r91_160) (join_interval r91_192 r91_224)))
theorem residual_extension_8_91 : familyInterval 8 reps8 reps9 91 92 := p91
#print axioms residual_extension_8_91
end Erdos151.Order67.ResidualAtlas
