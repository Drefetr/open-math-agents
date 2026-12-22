import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat87_0 : Array Nat := #[2137, 2465, 2601, 2465, 2137, 3393, 3393, 3393, 2585, 2465, 2601, 2465, 2585, 3457, 3457, 3457, 2137, 3393, 2601, 3393, 2137, 3393, 3393, 3393, 2585, 698, 2601, 698, 2585, 250, 634, 67]
private theorem r87_0 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat87_0 (by decide +kernel)
private def dat87_32 : Array Nat := #[2137, 2618, 2601, 2618, 2137, 2650, 2650, 2650, 2585, 2618, 2601, 2618, 2585, 634, 634, 67, 2137, 698, 2601, 442, 2137, 698, 2650, 67, 2585, 698, 2601, 67, 2585, 67, 67, 67]
private theorem r87_32 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat87_32 (by decide +kernel)
private def dat87_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r87_64 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat87_64 (by decide +kernel)
private def dat87_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r87_96 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat87_96 (by decide +kernel)
private def dat87_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r87_128 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat87_128 (by decide +kernel)
private def dat87_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r87_160 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat87_160 (by decide +kernel)
private def dat87_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r87_192 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat87_192 (by decide +kernel)
private def dat87_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r87_224 : insertionInterval 8 (reps8[87]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat87_224 (by decide +kernel)
private theorem p87 : familyInterval 8 reps8 reps9 87 88 := singleton_family (join_interval (join_interval (join_interval r87_0 r87_32) (join_interval r87_64 r87_96)) (join_interval (join_interval r87_128 r87_160) (join_interval r87_192 r87_224)))
theorem residual_extension_8_87 : familyInterval 8 reps8 reps9 87 88 := p87
#print axioms residual_extension_8_87
end Erdos151.Order67.ResidualAtlas
