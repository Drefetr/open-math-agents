import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat62_0 : Array Nat := #[2201, 2385, 2217, 3169, 2201, 2385, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_0 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat62_0 (by decide +kernel)
private def dat62_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_32 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat62_32 (by decide +kernel)
private def dat62_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_64 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat62_64 (by decide +kernel)
private def dat62_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_96 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat62_96 (by decide +kernel)
private def dat62_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_128 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat62_128 (by decide +kernel)
private def dat62_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_160 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat62_160 (by decide +kernel)
private def dat62_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_192 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat62_192 (by decide +kernel)
private def dat62_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r62_224 : insertionInterval 8 (reps8[62]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat62_224 (by decide +kernel)
private theorem p62 : familyInterval 8 reps8 reps9 62 63 := singleton_family (join_interval (join_interval (join_interval r62_0 r62_32) (join_interval r62_64 r62_96)) (join_interval (join_interval r62_128 r62_160) (join_interval r62_192 r62_224)))
theorem residual_extension_8_62 : familyInterval 8 reps8 reps9 62 63 := p62
#print axioms residual_extension_8_62
end Erdos151.Order67.ResidualAtlas
