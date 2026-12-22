import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat112_0 : Array Nat := #[2105, 2225, 2153, 2273, 2585, 2497, 2497, 2497, 2105, 2225, 634, 634, 2585, 1906406598696223605528676, 634, 634, 2105, 698, 2153, 698, 2585, 698, 2510870048794756744052836, 698, 2105, 698, 634, 250, 2585, 698, 634, 67]
private theorem r112_0 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat112_0 (by decide +kernel)
private def dat112_32 : Array Nat := #[2105, 2225, 2153, 2273, 2585, 2618, 2618, 826, 2105, 2225, 634, 634, 2585, 2618, 634, 67, 2105, 698, 2153, 698, 2585, 698, 2618, 67, 2105, 698, 634, 67, 2585, 67, 67, 67]
private theorem r112_32 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat112_32 (by decide +kernel)
private def dat112_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_64 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat112_64 (by decide +kernel)
private def dat112_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_96 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat112_96 (by decide +kernel)
private def dat112_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r112_128 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat112_128 (by decide +kernel)
private def dat112_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r112_160 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat112_160 (by decide +kernel)
private def dat112_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_192 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat112_192 (by decide +kernel)
private def dat112_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_224 : insertionInterval 8 (reps8[112]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat112_224 (by decide +kernel)
private theorem p112 : familyInterval 8 reps8 reps9 112 113 := singleton_family (join_interval (join_interval (join_interval r112_0 r112_32) (join_interval r112_64 r112_96)) (join_interval (join_interval r112_128 r112_160) (join_interval r112_192 r112_224)))
theorem residual_extension_8_112 : familyInterval 8 reps8 reps9 112 113 := p112
#print axioms residual_extension_8_112
end Erdos151.Order67.ResidualAtlas
