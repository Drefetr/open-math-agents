import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat143_0 : Array Nat := #[2105, 3121, 2217, 4283962982681525066367116, 2137, 3153, 2377, 4317140809742137039650932, 2105, 3121, 2217, 4357280346133982993842292, 2697, 3250, 2697, 5115099467965006823325716, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_0 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat143_0 (by decide +kernel)
private def dat143_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_32 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat143_32 (by decide +kernel)
private def dat143_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_64 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat143_64 (by decide +kernel)
private def dat143_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_96 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat143_96 (by decide +kernel)
private def dat143_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_128 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat143_128 (by decide +kernel)
private def dat143_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_160 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat143_160 (by decide +kernel)
private def dat143_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_192 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat143_192 (by decide +kernel)
private def dat143_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r143_224 : insertionInterval 8 (reps8[143]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat143_224 (by decide +kernel)
private theorem p143 : familyInterval 8 reps8 reps9 143 144 := singleton_family (join_interval (join_interval (join_interval r143_0 r143_32) (join_interval r143_64 r143_96)) (join_interval (join_interval r143_128 r143_160) (join_interval r143_192 r143_224)))
theorem residual_extension_8_143 : familyInterval 8 reps8 reps9 143 144 := p143
#print axioms residual_extension_8_143
end Erdos151.Order67.ResidualAtlas
