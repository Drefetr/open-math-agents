import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat43_0 : Array Nat := #[2105, 2609, 2217, 3746, 2137, 3666, 2377, 3522, 2105, 2609, 2217, 3746, 2441, 378, 2441, 378, 2105, 2609, 2377, 442, 2137, 3666, 2377, 442, 2105, 2609, 442, 442, 378, 378, 250, 67]
private theorem r43_0 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat43_0 (by decide +kernel)
private def dat43_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r43_32 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat43_32 (by decide +kernel)
private def dat43_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r43_64 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat43_64 (by decide +kernel)
private def dat43_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r43_96 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat43_96 (by decide +kernel)
private def dat43_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r43_128 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat43_128 (by decide +kernel)
private def dat43_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r43_160 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat43_160 (by decide +kernel)
private def dat43_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r43_192 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat43_192 (by decide +kernel)
private def dat43_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r43_224 : insertionInterval 8 (reps8[43]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat43_224 (by decide +kernel)
private theorem p43 : familyInterval 8 reps8 reps9 43 44 := singleton_family (join_interval (join_interval (join_interval r43_0 r43_32) (join_interval r43_64 r43_96)) (join_interval (join_interval r43_128 r43_160) (join_interval r43_192 r43_224)))
theorem residual_extension_8_43 : familyInterval 8 reps8 reps9 43 44 := p43
#print axioms residual_extension_8_43
end Erdos151.Order67.ResidualAtlas
