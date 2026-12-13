import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat5_0 : Array Nat := #[2153, 2161, 2153, 3841, 2633, 3217, 2633, 3841, 2217, 2225, 2217, 3841, 2825, 3217, 2825, 3841, 2153, 2161, 2153, 3841, 2633, 3345, 2633, 3841, 2825, 3345, 2825, 3841, 2825, 3345, 2825, 67]
private theorem r5_0 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat5_0 (by decide +kernel)
private def dat5_32 : Array Nat := #[2153, 2161, 2153, 250, 2633, 3217, 2633, 250, 2217, 2225, 2217, 250, 3217, 3217, 2282, 67, 2153, 2161, 2153, 250, 2633, 2290, 2633, 67, 2496, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r5_32 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat5_32 (by decide +kernel)
private def dat5_64 : Array Nat := #[2153, 2161, 2153, 250, 3217, 3217, 2282, 250, 2217, 2225, 2217, 250, 3217, 3217, 3474, 67, 2153, 2161, 2153, 250, 3345, 3345, 746, 67, 3345, 3345, 2890, 67, 3345, 67, 67, 67]
private theorem r5_64 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat5_64 (by decide +kernel)
private def dat5_96 : Array Nat := #[2153, 2161, 2153, 250, 3217, 3217, 2282, 67, 2217, 2225, 2217, 67, 3217, 67, 67, 67, 2153, 2161, 2153, 67, 746, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_96 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat5_96 (by decide +kernel)
private def dat5_128 : Array Nat := #[2153, 2161, 2153, 250, 2633, 2282, 2633, 250, 2217, 2225, 2217, 250, 2825, 1258, 2825, 67, 2153, 2161, 2153, 250, 2633, 2890, 2633, 67, 2825, 1866, 2825, 67, 2825, 67, 67, 67]
private theorem r5_128 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat5_128 (by decide +kernel)
private def dat5_160 : Array Nat := #[2153, 2161, 2153, 250, 2633, 2282, 2633, 67, 2217, 2225, 2217, 67, 2282, 67, 67, 67, 2153, 2161, 2153, 67, 2633, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_160 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat5_160 (by decide +kernel)
private def dat5_192 : Array Nat := #[2153, 2161, 2153, 250, 2282, 2282, 2282, 67, 2217, 2225, 2217, 67, 2282, 67, 67, 67, 2153, 2161, 2153, 67, 746, 67, 67, 67, 2890, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_192 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat5_192 (by decide +kernel)
private def dat5_224 : Array Nat := #[2153, 2161, 2153, 67, 2282, 67, 67, 67, 2217, 67, 67, 67, 67, 67, 67, 67, 2153, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_224 : insertionInterval 8 (reps8[5]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat5_224 (by decide +kernel)
private theorem p5 : familyInterval 8 reps8 reps9 5 6 := singleton_family (join_interval (join_interval (join_interval r5_0 r5_32) (join_interval r5_64 r5_96)) (join_interval (join_interval r5_128 r5_160) (join_interval r5_192 r5_224)))
theorem residual_extension_8_5 : familyInterval 8 reps8 reps9 5 6 := p5
#print axioms residual_extension_8_5
end Erdos151.Order67.ResidualAtlas
