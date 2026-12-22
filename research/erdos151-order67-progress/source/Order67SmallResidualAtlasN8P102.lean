import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat102_0 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 2377, 3393, 2105, 2609, 2217, 2721, 2441, 4465341368554975826282660, 2441, 4477265360031622650495124, 2105, 2609, 2377, 3393, 2137, 3153, 2377, 3393, 2105, 2609, 698, 698, 2618, 2664468070473432089757812, 250, 67]
private theorem r102_0 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat102_0 (by decide +kernel)
private def dat102_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 2618, 1370, 2105, 2609, 2217, 2721, 2618, 3306570949074644574406772, 378, 67, 2105, 2609, 698, 698, 2137, 3153, 442, 67, 2105, 2609, 698, 67, 2618, 67, 67, 67]
private theorem r102_32 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat102_32 (by decide +kernel)
private def dat102_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r102_64 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat102_64 (by decide +kernel)
private def dat102_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r102_96 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat102_96 (by decide +kernel)
private def dat102_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r102_128 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat102_128 (by decide +kernel)
private def dat102_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r102_160 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat102_160 (by decide +kernel)
private def dat102_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r102_192 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat102_192 (by decide +kernel)
private def dat102_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r102_224 : insertionInterval 8 (reps8[102]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat102_224 (by decide +kernel)
private theorem p102 : familyInterval 8 reps8 reps9 102 103 := singleton_family (join_interval (join_interval (join_interval r102_0 r102_32) (join_interval r102_64 r102_96)) (join_interval (join_interval r102_128 r102_160) (join_interval r102_192 r102_224)))
theorem residual_extension_8_102 : familyInterval 8 reps8 reps9 102 103 := p102
#print axioms residual_extension_8_102
end Erdos151.Order67.ResidualAtlas
