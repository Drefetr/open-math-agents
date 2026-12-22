import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat145_0 : Array Nat := #[2105, 3121, 2217, 3682, 2137, 3153, 2633, 4319565727943096635293820, 2105, 3121, 2217, 4359556645547265401389164, 2329, 3378, 2441, 5114813039028703661162532, 2105, 3121, 2633, 442, 2137, 3153, 2633, 442, 2105, 3121, 250, 250, 2329, 746, 250, 67]
private theorem r145_0 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat145_0 (by decide +kernel)
private def dat145_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r145_32 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat145_32 (by decide +kernel)
private def dat145_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r145_64 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat145_64 (by decide +kernel)
private def dat145_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r145_96 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat145_96 (by decide +kernel)
private def dat145_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r145_128 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat145_128 (by decide +kernel)
private def dat145_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r145_160 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat145_160 (by decide +kernel)
private def dat145_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r145_192 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat145_192 (by decide +kernel)
private def dat145_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r145_224 : insertionInterval 8 (reps8[145]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat145_224 (by decide +kernel)
private theorem p145 : familyInterval 8 reps8 reps9 145 146 := singleton_family (join_interval (join_interval (join_interval r145_0 r145_32) (join_interval r145_64 r145_96)) (join_interval (join_interval r145_128 r145_160) (join_interval r145_192 r145_224)))
theorem residual_extension_8_145 : familyInterval 8 reps8 reps9 145 146 := p145
#print axioms residual_extension_8_145
end Erdos151.Order67.ResidualAtlas
