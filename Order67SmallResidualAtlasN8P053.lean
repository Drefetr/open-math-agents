import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat53_0 : Array Nat := #[2105, 2353, 2217, 2465, 2137, 2385, 2633, 4321189725968754219319460, 2105, 2353, 2217, 2465, 3209, 2482, 3209, 5069673899062913520009332, 2105, 2353, 2633, 2418, 2137, 2385, 2633, 5109951786036853027209332, 2105, 2353, 3593, 250, 3593, 250, 3593, 67]
private theorem r53_0 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat53_0 (by decide +kernel)
private def dat53_32 : Array Nat := #[2105, 378, 2217, 378, 2137, 378, 2633, 378, 2105, 378, 2217, 378, 3209, 378, 3209, 67, 2105, 378, 2633, 378, 2137, 378, 2633, 67, 2105, 250, 3593, 67, 3593, 67, 67, 67]
private theorem r53_32 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat53_32 (by decide +kernel)
private def dat53_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_64 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat53_64 (by decide +kernel)
private def dat53_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_96 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat53_96 (by decide +kernel)
private def dat53_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r53_128 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat53_128 (by decide +kernel)
private def dat53_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r53_160 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat53_160 (by decide +kernel)
private def dat53_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_192 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat53_192 (by decide +kernel)
private def dat53_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_224 : insertionInterval 8 (reps8[53]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat53_224 (by decide +kernel)
private theorem p53 : familyInterval 8 reps8 reps9 53 54 := singleton_family (join_interval (join_interval (join_interval r53_0 r53_32) (join_interval r53_64 r53_96)) (join_interval (join_interval r53_128 r53_160) (join_interval r53_192 r53_224)))
theorem residual_extension_8_53 : familyInterval 8 reps8 reps9 53 54 := p53
#print axioms residual_extension_8_53
end Erdos151.Order67.ResidualAtlas
