import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat71_0 : Array Nat := #[2217, 2225, 2217, 442, 2377, 2385, 2377, 442, 2217, 2225, 2217, 442, 490, 490, 490, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_0 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat71_0 (by decide +kernel)
private def dat71_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_32 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat71_32 (by decide +kernel)
private def dat71_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_64 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat71_64 (by decide +kernel)
private def dat71_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_96 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat71_96 (by decide +kernel)
private def dat71_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_128 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat71_128 (by decide +kernel)
private def dat71_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_160 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat71_160 (by decide +kernel)
private def dat71_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_192 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat71_192 (by decide +kernel)
private def dat71_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_224 : insertionInterval 8 (reps8[71]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat71_224 (by decide +kernel)
private theorem p71 : familyInterval 8 reps8 reps9 71 72 := singleton_family (join_interval (join_interval (join_interval r71_0 r71_32) (join_interval r71_64 r71_96)) (join_interval (join_interval r71_128 r71_160) (join_interval r71_192 r71_224)))
theorem residual_extension_8_71 : familyInterval 8 reps8 reps9 71 72 := p71
#print axioms residual_extension_8_71
end Erdos151.Order67.ResidualAtlas
