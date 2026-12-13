import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat10_0 : Array Nat := #[2105, 3841, 3841, 3841, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_0 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat10_0 (by decide +kernel)
private def dat10_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_32 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat10_32 (by decide +kernel)
private def dat10_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_64 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat10_64 (by decide +kernel)
private def dat10_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_96 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat10_96 (by decide +kernel)
private def dat10_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_128 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat10_128 (by decide +kernel)
private def dat10_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_160 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat10_160 (by decide +kernel)
private def dat10_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_192 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat10_192 (by decide +kernel)
private def dat10_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r10_224 : insertionInterval 8 (reps8[10]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat10_224 (by decide +kernel)
private theorem p10 : familyInterval 8 reps8 reps9 10 11 := singleton_family (join_interval (join_interval (join_interval r10_0 r10_32) (join_interval r10_64 r10_96)) (join_interval (join_interval r10_128 r10_160) (join_interval r10_192 r10_224)))
theorem residual_extension_8_10 : familyInterval 8 reps8 reps9 10 11 := p10
#print axioms residual_extension_8_10
end Erdos151.Order67.ResidualAtlas
