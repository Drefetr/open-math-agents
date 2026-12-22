import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat57_0 : Array Nat := #[2201, 2385, 2217, 3617, 2201, 2385, 3649, 3649, 2201, 3617, 2217, 3617, 2201, 2458, 2458, 2458, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_0 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat57_0 (by decide +kernel)
private def dat57_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_32 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat57_32 (by decide +kernel)
private def dat57_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_64 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat57_64 (by decide +kernel)
private def dat57_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_96 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat57_96 (by decide +kernel)
private def dat57_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_128 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat57_128 (by decide +kernel)
private def dat57_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_160 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat57_160 (by decide +kernel)
private def dat57_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_192 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat57_192 (by decide +kernel)
private def dat57_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r57_224 : insertionInterval 8 (reps8[57]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat57_224 (by decide +kernel)
private theorem p57 : familyInterval 8 reps8 reps9 57 58 := singleton_family (join_interval (join_interval (join_interval r57_0 r57_32) (join_interval r57_64 r57_96)) (join_interval (join_interval r57_128 r57_160) (join_interval r57_192 r57_224)))
theorem residual_extension_8_57 : familyInterval 8 reps8 reps9 57 58 := p57
#print axioms residual_extension_8_57
end Erdos151.Order67.ResidualAtlas
