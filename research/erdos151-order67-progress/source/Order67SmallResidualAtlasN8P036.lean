import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat36_0 : Array Nat := #[2105, 2609, 2153, 3874, 2201, 3601, 2249, 4470056571930701130694716, 2105, 2609, 250, 250, 2201, 3601, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_0 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat36_0 (by decide +kernel)
private def dat36_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_32 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat36_32 (by decide +kernel)
private def dat36_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_64 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat36_64 (by decide +kernel)
private def dat36_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_96 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat36_96 (by decide +kernel)
private def dat36_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_128 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat36_128 (by decide +kernel)
private def dat36_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_160 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat36_160 (by decide +kernel)
private def dat36_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_192 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat36_192 (by decide +kernel)
private def dat36_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r36_224 : insertionInterval 8 (reps8[36]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat36_224 (by decide +kernel)
private theorem p36 : familyInterval 8 reps8 reps9 36 37 := singleton_family (join_interval (join_interval (join_interval r36_0 r36_32) (join_interval r36_64 r36_96)) (join_interval (join_interval r36_128 r36_160) (join_interval r36_192 r36_224)))
theorem residual_extension_8_36 : familyInterval 8 reps8 reps9 36 37 := p36
#print axioms residual_extension_8_36
end Erdos151.Order67.ResidualAtlas
