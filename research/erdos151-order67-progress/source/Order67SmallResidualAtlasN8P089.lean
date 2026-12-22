import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat89_0 : Array Nat := #[2153, 2161, 2153, 250, 2633, 3217, 2633, 250, 2217, 2225, 2217, 250, 2825, 3217, 2825, 250, 2153, 2161, 2153, 250, 2633, 3345, 2633, 250, 2825, 3345, 2825, 250, 2825, 3345, 2825, 67]
private theorem r89_0 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat89_0 (by decide +kernel)
private def dat89_32 : Array Nat := #[2153, 2161, 2153, 250, 2633, 3217, 2633, 250, 2217, 2225, 2217, 250, 3217, 3217, 2282, 67, 2153, 2161, 2153, 250, 2633, 874, 2633, 67, 2496, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r89_32 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat89_32 (by decide +kernel)
private def dat89_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_64 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat89_64 (by decide +kernel)
private def dat89_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_96 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat89_96 (by decide +kernel)
private def dat89_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r89_128 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat89_128 (by decide +kernel)
private def dat89_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r89_160 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat89_160 (by decide +kernel)
private def dat89_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_192 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat89_192 (by decide +kernel)
private def dat89_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_224 : insertionInterval 8 (reps8[89]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat89_224 (by decide +kernel)
private theorem p89 : familyInterval 8 reps8 reps9 89 90 := singleton_family (join_interval (join_interval (join_interval r89_0 r89_32) (join_interval r89_64 r89_96)) (join_interval (join_interval r89_128 r89_160) (join_interval r89_192 r89_224)))
theorem residual_extension_8_89 : familyInterval 8 reps8 reps9 89 90 := p89
#print axioms residual_extension_8_89
end Erdos151.Order67.ResidualAtlas
