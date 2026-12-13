import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat123_0 : Array Nat := #[2105, 3217, 2345, 3265, 2377, 3217, 2377, 3265, 2105, 3217, 2345, 3730, 3217, 3217, 378, 378, 2105, 2362, 2345, 2858, 2377, 698, 2377, 698, 2105, 2362, 2345, 2362, 378, 250, 378, 67]
private theorem r123_0 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat123_0 (by decide +kernel)
private def dat123_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r123_32 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat123_32 (by decide +kernel)
private def dat123_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r123_64 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat123_64 (by decide +kernel)
private def dat123_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r123_96 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat123_96 (by decide +kernel)
private def dat123_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r123_128 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat123_128 (by decide +kernel)
private def dat123_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r123_160 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat123_160 (by decide +kernel)
private def dat123_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r123_192 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat123_192 (by decide +kernel)
private def dat123_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r123_224 : insertionInterval 8 (reps8[123]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat123_224 (by decide +kernel)
private theorem p123 : familyInterval 8 reps8 reps9 123 124 := singleton_family (join_interval (join_interval (join_interval r123_0 r123_32) (join_interval r123_64 r123_96)) (join_interval (join_interval r123_128 r123_160) (join_interval r123_192 r123_224)))
theorem residual_extension_8_123 : familyInterval 8 reps8 reps9 123 124 := p123
#print axioms residual_extension_8_123
end Erdos151.Order67.ResidualAtlas
