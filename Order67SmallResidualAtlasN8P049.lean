import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat49_0 : Array Nat := #[2105, 2225, 2377, 3233, 2329, 2514, 2377, 3778, 2105, 2225, 3233, 3233, 2329, 378, 378, 378, 2105, 442, 2377, 442, 2329, 442, 2377, 442, 2105, 442, 2362, 442, 2329, 250, 378, 67]
private theorem r49_0 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat49_0 (by decide +kernel)
private def dat49_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_32 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat49_32 (by decide +kernel)
private def dat49_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r49_64 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat49_64 (by decide +kernel)
private def dat49_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_96 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat49_96 (by decide +kernel)
private def dat49_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r49_128 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat49_128 (by decide +kernel)
private def dat49_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_160 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat49_160 (by decide +kernel)
private def dat49_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r49_192 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat49_192 (by decide +kernel)
private def dat49_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_224 : insertionInterval 8 (reps8[49]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat49_224 (by decide +kernel)
private theorem p49 : familyInterval 8 reps8 reps9 49 50 := singleton_family (join_interval (join_interval (join_interval r49_0 r49_32) (join_interval r49_64 r49_96)) (join_interval (join_interval r49_128 r49_160) (join_interval r49_192 r49_224)))
theorem residual_extension_8_49 : familyInterval 8 reps8 reps9 49 50 := p49
#print axioms residual_extension_8_49
end Erdos151.Order67.ResidualAtlas
