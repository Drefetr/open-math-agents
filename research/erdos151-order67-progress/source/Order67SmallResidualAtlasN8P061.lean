import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat61_0 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 250, 2329, 2385, 2345, 2401, 2329, 2385, 442, 442, 2329, 474, 2345, 474, 2329, 474, 442, 67]
private theorem r61_0 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat61_0 (by decide +kernel)
private def dat61_32 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2585, 3169, 3169, 3169, 2585, 4477579348886587407077460, 442, 67, 2585, 474, 4477579958983599443214420, 67, 2585, 67, 67, 67]
private theorem r61_32 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat61_32 (by decide +kernel)
private def dat61_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r61_64 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat61_64 (by decide +kernel)
private def dat61_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r61_96 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat61_96 (by decide +kernel)
private def dat61_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r61_128 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat61_128 (by decide +kernel)
private def dat61_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r61_160 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat61_160 (by decide +kernel)
private def dat61_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r61_192 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat61_192 (by decide +kernel)
private def dat61_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r61_224 : insertionInterval 8 (reps8[61]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat61_224 (by decide +kernel)
private theorem p61 : familyInterval 8 reps8 reps9 61 62 := singleton_family (join_interval (join_interval (join_interval r61_0 r61_32) (join_interval r61_64 r61_96)) (join_interval (join_interval r61_128 r61_160) (join_interval r61_192 r61_224)))
theorem residual_extension_8_61 : familyInterval 8 reps8 reps9 61 62 := p61
#print axioms residual_extension_8_61
end Erdos151.Order67.ResidualAtlas
