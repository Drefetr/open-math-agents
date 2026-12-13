import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat107_0 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2641, 2377, 4538391490551686985056268, 2105, 2609, 2217, 2721, 2441, 634, 2441, 634, 2105, 2609, 2377, 698, 2137, 2641, 2377, 698, 2105, 2609, 698, 698, 634, 634, 250, 67]
private theorem r107_0 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat107_0 (by decide +kernel)
private def dat107_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2641, 1338, 1338, 2105, 2609, 2217, 2721, 634, 634, 378, 67, 2105, 2609, 698, 698, 2137, 2641, 442, 67, 2105, 2609, 698, 67, 634, 67, 67, 67]
private theorem r107_32 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat107_32 (by decide +kernel)
private def dat107_64 : Array Nat := #[2105, 3121, 2217, 3242, 2137, 3162, 2377, 2506, 2105, 3121, 2217, 3242, 2441, 634, 2441, 67, 2105, 3121, 2377, 698, 2137, 3162, 2377, 67, 2105, 3121, 698, 67, 634, 67, 67, 67]
private theorem r107_64 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat107_64 (by decide +kernel)
private def dat107_96 : Array Nat := #[2105, 3121, 2217, 3130, 2137, 3130, 826, 67, 2105, 3121, 2217, 67, 634, 67, 67, 67, 2105, 3121, 698, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r107_96 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat107_96 (by decide +kernel)
private def dat107_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r107_128 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat107_128 (by decide +kernel)
private def dat107_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r107_160 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat107_160 (by decide +kernel)
private def dat107_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r107_192 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat107_192 (by decide +kernel)
private def dat107_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r107_224 : insertionInterval 8 (reps8[107]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat107_224 (by decide +kernel)
private theorem p107 : familyInterval 8 reps8 reps9 107 108 := singleton_family (join_interval (join_interval (join_interval r107_0 r107_32) (join_interval r107_64 r107_96)) (join_interval (join_interval r107_128 r107_160) (join_interval r107_192 r107_224)))
theorem residual_extension_8_107 : familyInterval 8 reps8 reps9 107 108 := p107
#print axioms residual_extension_8_107
end Erdos151.Order67.ResidualAtlas
