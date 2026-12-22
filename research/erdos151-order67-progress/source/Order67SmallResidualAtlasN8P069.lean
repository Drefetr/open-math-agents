import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat69_0 : Array Nat := #[2217, 2385, 2217, 621925172635459826497572, 2385, 2385, 442, 442, 2217, 474, 2217, 474, 2458, 474, 442, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_0 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat69_0 (by decide +kernel)
private def dat69_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_32 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat69_32 (by decide +kernel)
private def dat69_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_64 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat69_64 (by decide +kernel)
private def dat69_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_96 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat69_96 (by decide +kernel)
private def dat69_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_128 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat69_128 (by decide +kernel)
private def dat69_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_160 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat69_160 (by decide +kernel)
private def dat69_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_192 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat69_192 (by decide +kernel)
private def dat69_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r69_224 : insertionInterval 8 (reps8[69]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat69_224 (by decide +kernel)
private theorem p69 : familyInterval 8 reps8 reps9 69 70 := singleton_family (join_interval (join_interval (join_interval r69_0 r69_32) (join_interval r69_64 r69_96)) (join_interval (join_interval r69_128 r69_160) (join_interval r69_192 r69_224)))
theorem residual_extension_8_69 : familyInterval 8 reps8 reps9 69 70 := p69
#print axioms residual_extension_8_69
end Erdos151.Order67.ResidualAtlas
