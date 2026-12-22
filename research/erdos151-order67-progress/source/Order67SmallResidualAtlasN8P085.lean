import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat85_0 : Array Nat := #[2105, 2225, 2377, 3265, 2377, 3265, 2377, 3265, 2105, 2225, 2234, 2738, 2234, 2738, 250, 250, 2105, 2609, 2377, 3393, 2377, 3393, 2377, 3393, 2105, 2609, 2618, 2618, 2618, 2618, 250, 67]
private theorem r85_0 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat85_0 (by decide +kernel)
private def dat85_32 : Array Nat := #[2105, 2225, 3265, 3265, 3265, 3265, 3265, 3265, 2105, 2225, 2234, 2738, 2234, 2738, 250, 67, 2105, 2609, 2234, 2618, 2234, 2618, 442, 67, 2105, 2609, 2234, 67, 2234, 67, 67, 67]
private theorem r85_32 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat85_32 (by decide +kernel)
private def dat85_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r85_64 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat85_64 (by decide +kernel)
private def dat85_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r85_96 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat85_96 (by decide +kernel)
private def dat85_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r85_128 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat85_128 (by decide +kernel)
private def dat85_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r85_160 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat85_160 (by decide +kernel)
private def dat85_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r85_192 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat85_192 (by decide +kernel)
private def dat85_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r85_224 : insertionInterval 8 (reps8[85]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat85_224 (by decide +kernel)
private theorem p85 : familyInterval 8 reps8 reps9 85 86 := singleton_family (join_interval (join_interval (join_interval r85_0 r85_32) (join_interval r85_64 r85_96)) (join_interval (join_interval r85_128 r85_160) (join_interval r85_192 r85_224)))
theorem residual_extension_8_85 : familyInterval 8 reps8 reps9 85 86 := p85
#print axioms residual_extension_8_85
end Erdos151.Order67.ResidualAtlas
