import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat78_0 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3593, 250, 2201, 2449, 2217, 2465, 2201, 2449, 3593, 250, 2137, 2385, 2153, 2401, 2137, 2385, 3593, 250, 2585, 4467878158281733835882628, 3113, 5079526041162845805674580, 2585, 5114943823561880746623060, 3593, 67]
private theorem r78_0 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat78_0 (by decide +kernel)
private def dat78_32 : Array Nat := #[2137, 474, 2153, 474, 2137, 474, 3593, 250, 2201, 474, 2217, 474, 2201, 474, 3593, 67, 2137, 474, 2153, 474, 2137, 474, 3593, 67, 2585, 474, 3113, 67, 2585, 67, 67, 67]
private theorem r78_32 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat78_32 (by decide +kernel)
private def dat78_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r78_64 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat78_64 (by decide +kernel)
private def dat78_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r78_96 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat78_96 (by decide +kernel)
private def dat78_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r78_128 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat78_128 (by decide +kernel)
private def dat78_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r78_160 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat78_160 (by decide +kernel)
private def dat78_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r78_192 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat78_192 (by decide +kernel)
private def dat78_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r78_224 : insertionInterval 8 (reps8[78]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat78_224 (by decide +kernel)
private theorem p78 : familyInterval 8 reps8 reps9 78 79 := singleton_family (join_interval (join_interval (join_interval r78_0 r78_32) (join_interval r78_64 r78_96)) (join_interval (join_interval r78_128 r78_160) (join_interval r78_192 r78_224)))
theorem residual_extension_8_78 : familyInterval 8 reps8 reps9 78 79 := p78
#print axioms residual_extension_8_78
end Erdos151.Order67.ResidualAtlas
