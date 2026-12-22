import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat9_0 : Array Nat := #[2105, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_0 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat9_0 (by decide +kernel)
private def dat9_32 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_32 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat9_32 (by decide +kernel)
private def dat9_64 : Array Nat := #[51, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_64 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat9_64 (by decide +kernel)
private def dat9_96 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_96 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat9_96 (by decide +kernel)
private def dat9_128 : Array Nat := #[59, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_128 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat9_128 (by decide +kernel)
private def dat9_160 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_160 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat9_160 (by decide +kernel)
private def dat9_192 : Array Nat := #[51, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_192 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat9_192 (by decide +kernel)
private def dat9_224 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r9_224 : insertionInterval 8 (reps8[9]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat9_224 (by decide +kernel)
private theorem p9 : familyInterval 8 reps8 reps9 9 10 := singleton_family (join_interval (join_interval (join_interval r9_0 r9_32) (join_interval r9_64 r9_96)) (join_interval (join_interval r9_128 r9_160) (join_interval r9_192 r9_224)))
theorem residual_extension_8_9 : familyInterval 8 reps8 reps9 9 10 := p9
#print axioms residual_extension_8_9
end Erdos151.Order67.ResidualAtlas
