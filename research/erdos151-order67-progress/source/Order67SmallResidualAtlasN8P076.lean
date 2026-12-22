import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat76_0 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 250, 250, 2201, 2705, 2217, 2081134293820472499050652, 2201, 2705, 250, 250, 2137, 2385, 2153, 2401, 2137, 2385, 250, 250, 3113, 2833, 3113, 3426, 2833, 2833, 250, 67]
private theorem r76_0 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat76_0 (by decide +kernel)
private def dat76_32 : Array Nat := #[2137, 2705, 2153, 474, 2137, 2705, 250, 250, 2201, 2705, 2217, 474, 2201, 2705, 250, 67, 2137, 474, 2153, 474, 2137, 474, 250, 67, 3113, 474, 3113, 67, 3306139686485321457893596, 67, 67, 67]
private theorem r76_32 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat76_32 (by decide +kernel)
private def dat76_64 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 250, 250, 2201, 730, 2217, 730, 2201, 730, 250, 67, 2137, 2385, 2153, 2401, 2137, 2385, 250, 67, 3113, 730, 3113, 67, 3178, 67, 67, 67]
private theorem r76_64 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat76_64 (by decide +kernel)
private def dat76_96 : Array Nat := #[2137, 474, 2153, 474, 2137, 474, 250, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 2137, 474, 2153, 67, 2137, 67, 67, 67, 3113, 67, 67, 67, 67, 67, 67, 67]
private theorem r76_96 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat76_96 (by decide +kernel)
private def dat76_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r76_128 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat76_128 (by decide +kernel)
private def dat76_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r76_160 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat76_160 (by decide +kernel)
private def dat76_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r76_192 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat76_192 (by decide +kernel)
private def dat76_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r76_224 : insertionInterval 8 (reps8[76]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat76_224 (by decide +kernel)
private theorem p76 : familyInterval 8 reps8 reps9 76 77 := singleton_family (join_interval (join_interval (join_interval r76_0 r76_32) (join_interval r76_64 r76_96)) (join_interval (join_interval r76_128 r76_160) (join_interval r76_192 r76_224)))
theorem residual_extension_8_76 : familyInterval 8 reps8 reps9 76 77 := p76
#print axioms residual_extension_8_76
end Erdos151.Order67.ResidualAtlas
