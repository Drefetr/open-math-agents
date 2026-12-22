import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat40_0 : Array Nat := #[2105, 2385, 2217, 3746, 2137, 2385, 3274, 3906, 2105, 2866, 2217, 3746, 250, 250, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_0 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat40_0 (by decide +kernel)
private def dat40_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_32 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat40_32 (by decide +kernel)
private def dat40_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_64 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat40_64 (by decide +kernel)
private def dat40_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_96 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat40_96 (by decide +kernel)
private def dat40_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_128 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat40_128 (by decide +kernel)
private def dat40_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_160 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat40_160 (by decide +kernel)
private def dat40_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_192 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat40_192 (by decide +kernel)
private def dat40_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_224 : insertionInterval 8 (reps8[40]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat40_224 (by decide +kernel)
private theorem p40 : familyInterval 8 reps8 reps9 40 41 := singleton_family (join_interval (join_interval (join_interval r40_0 r40_32) (join_interval r40_64 r40_96)) (join_interval (join_interval r40_128 r40_160) (join_interval r40_192 r40_224)))
theorem residual_extension_8_40 : familyInterval 8 reps8 reps9 40 41 := p40
#print axioms residual_extension_8_40
end Erdos151.Order67.ResidualAtlas
