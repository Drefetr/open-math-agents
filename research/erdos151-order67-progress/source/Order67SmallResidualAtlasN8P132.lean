import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat132_0 : Array Nat := #[2105, 3121, 2377, 3233, 2137, 1488285661624057806790756, 2377, 1476673410764931829272628, 2105, 3121, 3233, 3233, 378, 378, 378, 378, 2105, 3121, 2377, 442, 2137, 2394, 2377, 442, 2105, 3121, 2362, 442, 378, 378, 378, 67]
private theorem r132_0 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat132_0 (by decide +kernel)
private def dat132_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_32 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat132_32 (by decide +kernel)
private def dat132_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r132_64 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat132_64 (by decide +kernel)
private def dat132_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_96 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat132_96 (by decide +kernel)
private def dat132_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r132_128 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat132_128 (by decide +kernel)
private def dat132_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_160 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat132_160 (by decide +kernel)
private def dat132_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r132_192 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat132_192 (by decide +kernel)
private def dat132_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r132_224 : insertionInterval 8 (reps8[132]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat132_224 (by decide +kernel)
private theorem p132 : familyInterval 8 reps8 reps9 132 133 := singleton_family (join_interval (join_interval (join_interval r132_0 r132_32) (join_interval r132_64 r132_96)) (join_interval (join_interval r132_128 r132_160) (join_interval r132_192 r132_224)))
theorem residual_extension_8_132 : familyInterval 8 reps8 reps9 132 133 := p132
#print axioms residual_extension_8_132
end Erdos151.Order67.ResidualAtlas
