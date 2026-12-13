import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat134_0 : Array Nat := #[2105, 2609, 2217, 3233, 2137, 2641, 2377, 4470939164885267264864452, 2105, 2609, 2217, 3233, 2441, 634, 2441, 634, 2105, 2609, 2377, 1210, 2137, 2641, 2377, 1210, 2105, 2609, 1210, 1210, 634, 634, 250, 67]
private theorem r134_0 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat134_0 (by decide +kernel)
private def dat134_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r134_32 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat134_32 (by decide +kernel)
private def dat134_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r134_64 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat134_64 (by decide +kernel)
private def dat134_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r134_96 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat134_96 (by decide +kernel)
private def dat134_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r134_128 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat134_128 (by decide +kernel)
private def dat134_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r134_160 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat134_160 (by decide +kernel)
private def dat134_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r134_192 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat134_192 (by decide +kernel)
private def dat134_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r134_224 : insertionInterval 8 (reps8[134]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat134_224 (by decide +kernel)
private theorem p134 : familyInterval 8 reps8 reps9 134 135 := singleton_family (join_interval (join_interval (join_interval r134_0 r134_32) (join_interval r134_64 r134_96)) (join_interval (join_interval r134_128 r134_160) (join_interval r134_192 r134_224)))
theorem residual_extension_8_134 : familyInterval 8 reps8 reps9 134 135 := p134
#print axioms residual_extension_8_134
end Erdos151.Order67.ResidualAtlas
