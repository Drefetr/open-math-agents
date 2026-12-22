import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat35_0 : Array Nat := #[2217, 2385, 2217, 2282, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_0 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat35_0 (by decide +kernel)
private def dat35_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_32 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat35_32 (by decide +kernel)
private def dat35_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_64 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat35_64 (by decide +kernel)
private def dat35_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_96 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat35_96 (by decide +kernel)
private def dat35_128 : Array Nat := #[59, 59, 59, 59, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_128 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat35_128 (by decide +kernel)
private def dat35_160 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_160 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat35_160 (by decide +kernel)
private def dat35_192 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_192 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat35_192 (by decide +kernel)
private def dat35_224 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r35_224 : insertionInterval 8 (reps8[35]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat35_224 (by decide +kernel)
private theorem p35 : familyInterval 8 reps8 reps9 35 36 := singleton_family (join_interval (join_interval (join_interval r35_0 r35_32) (join_interval r35_64 r35_96)) (join_interval (join_interval r35_128 r35_160) (join_interval r35_192 r35_224)))
theorem residual_extension_8_35 : familyInterval 8 reps8 reps9 35 36 := p35
#print axioms residual_extension_8_35
end Erdos151.Order67.ResidualAtlas
