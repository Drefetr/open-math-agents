import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat115_0 : Array Nat := #[2585, 2385, 2217, 2273, 2585, 2385, 2697, 1394, 2585, 3345, 2217, 746, 2585, 3345, 2697, 634, 2585, 2385, 2401, 2401, 2585, 2385, 698, 698, 2585, 3345, 3610, 730, 2585, 3345, 698, 67]
private theorem r115_0 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat115_0 (by decide +kernel)
private def dat115_32 : Array Nat := #[2585, 2273, 2217, 2273, 2585, 3610, 2697, 1338, 2585, 1370, 2217, 1370, 2585, 1370, 2697, 67, 2585, 3610, 3610, 3610, 2585, 3610, 698, 67, 2585, 1370, 3610, 67, 2585, 67, 67, 67]
private theorem r115_32 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat115_32 (by decide +kernel)
private def dat115_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r115_64 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat115_64 (by decide +kernel)
private def dat115_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r115_96 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat115_96 (by decide +kernel)
private def dat115_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r115_128 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat115_128 (by decide +kernel)
private def dat115_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r115_160 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat115_160 (by decide +kernel)
private def dat115_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r115_192 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat115_192 (by decide +kernel)
private def dat115_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r115_224 : insertionInterval 8 (reps8[115]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat115_224 (by decide +kernel)
private theorem p115 : familyInterval 8 reps8 reps9 115 116 := singleton_family (join_interval (join_interval (join_interval r115_0 r115_32) (join_interval r115_64 r115_96)) (join_interval (join_interval r115_128 r115_160) (join_interval r115_192 r115_224)))
theorem residual_extension_8_115 : familyInterval 8 reps8 reps9 115 116 := p115
#print axioms residual_extension_8_115
end Erdos151.Order67.ResidualAtlas
