import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat118_0 : Array Nat := #[2105, 2225, 2377, 3233, 2329, 1488285188746096815415420, 2377, 1264028568454663004983356, 2105, 2225, 3233, 3233, 2329, 2738, 378, 378, 2105, 698, 2377, 698, 2329, 698, 2377, 698, 2105, 698, 2362, 698, 2329, 698, 378, 67]
private theorem r118_0 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat118_0 (by decide +kernel)
private def dat118_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r118_32 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat118_32 (by decide +kernel)
private def dat118_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r118_64 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat118_64 (by decide +kernel)
private def dat118_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r118_96 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat118_96 (by decide +kernel)
private def dat118_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r118_128 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat118_128 (by decide +kernel)
private def dat118_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r118_160 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat118_160 (by decide +kernel)
private def dat118_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r118_192 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat118_192 (by decide +kernel)
private def dat118_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r118_224 : insertionInterval 8 (reps8[118]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat118_224 (by decide +kernel)
private theorem p118 : familyInterval 8 reps8 reps9 118 119 := singleton_family (join_interval (join_interval (join_interval r118_0 r118_32) (join_interval r118_64 r118_96)) (join_interval (join_interval r118_128 r118_160) (join_interval r118_192 r118_224)))
theorem residual_extension_8_118 : familyInterval 8 reps8 reps9 118 119 := p118
#print axioms residual_extension_8_118
end Erdos151.Order67.ResidualAtlas
