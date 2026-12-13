import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat133_0 : Array Nat := #[2105, 3121, 2345, 2753, 2377, 3217, 2377, 2753, 2105, 3121, 2345, 3378, 3217, 3217, 378, 378, 2105, 3121, 2345, 2890, 2377, 2362, 2377, 2890, 2105, 3121, 2345, 2362, 2362, 2362, 378, 67]
private theorem r133_0 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat133_0 (by decide +kernel)
private def dat133_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r133_32 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat133_32 (by decide +kernel)
private def dat133_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r133_64 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat133_64 (by decide +kernel)
private def dat133_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r133_96 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat133_96 (by decide +kernel)
private def dat133_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r133_128 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat133_128 (by decide +kernel)
private def dat133_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r133_160 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat133_160 (by decide +kernel)
private def dat133_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r133_192 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat133_192 (by decide +kernel)
private def dat133_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r133_224 : insertionInterval 8 (reps8[133]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat133_224 (by decide +kernel)
private theorem p133 : familyInterval 8 reps8 reps9 133 134 := singleton_family (join_interval (join_interval (join_interval r133_0 r133_32) (join_interval r133_64 r133_96)) (join_interval (join_interval r133_128 r133_160) (join_interval r133_192 r133_224)))
theorem residual_extension_8_133 : familyInterval 8 reps8 reps9 133 134 := p133
#print axioms residual_extension_8_133
end Erdos151.Order67.ResidualAtlas
