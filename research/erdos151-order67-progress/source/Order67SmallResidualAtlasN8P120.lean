import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat120_0 : Array Nat := #[2329, 3233, 2345, 3233, 2329, 3265, 2633, 3265, 2329, 3233, 2345, 3233, 2329, 2482, 2160, 2160, 2329, 442, 2345, 442, 2329, 442, 2633, 442, 2329, 442, 2345, 442, 2329, 442, 2160, 67]
private theorem r120_0 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat120_0 (by decide +kernel)
private def dat120_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r120_32 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat120_32 (by decide +kernel)
private def dat120_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r120_64 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat120_64 (by decide +kernel)
private def dat120_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r120_96 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat120_96 (by decide +kernel)
private def dat120_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r120_128 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat120_128 (by decide +kernel)
private def dat120_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r120_160 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat120_160 (by decide +kernel)
private def dat120_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r120_192 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat120_192 (by decide +kernel)
private def dat120_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r120_224 : insertionInterval 8 (reps8[120]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat120_224 (by decide +kernel)
private theorem p120 : familyInterval 8 reps8 reps9 120 121 := singleton_family (join_interval (join_interval (join_interval r120_0 r120_32) (join_interval r120_64 r120_96)) (join_interval (join_interval r120_128 r120_160) (join_interval r120_192 r120_224)))
theorem residual_extension_8_120 : familyInterval 8 reps8 reps9 120 121 := p120
#print axioms residual_extension_8_120
end Erdos151.Order67.ResidualAtlas
