import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat3_0 : Array Nat := #[2105, 3649, 2217, 3649, 2137, 3649, 3649, 3649, 2105, 3457, 2217, 3457, 3457, 3457, 3457, 3457, 2105, 3649, 3649, 3649, 2137, 3649, 3649, 3649, 2105, 3841, 3841, 3841, 3841, 3841, 3841, 67]
private theorem r3_0 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat3_0 (by decide +kernel)
private def dat3_32 : Array Nat := #[2105, 3649, 2217, 3649, 2137, 3649, 3649, 3649, 2105, 2170, 2217, 442, 2400, 2400, 2400, 67, 2105, 3649, 3649, 3649, 2137, 3649, 3649, 67, 2105, 250, 250, 67, 2400, 67, 67, 67]
private theorem r3_32 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat3_32 (by decide +kernel)
private def dat3_64 : Array Nat := #[2105, 3457, 2217, 3457, 2137, 3457, 3457, 3457, 2105, 3457, 2217, 3457, 3457, 3457, 3457, 67, 2105, 634, 2704, 2704, 2137, 634, 2704, 67, 2105, 250, 2704, 67, 250, 67, 67, 67]
private theorem r3_64 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat3_64 (by decide +kernel)
private def dat3_96 : Array Nat := #[2105, 634, 2217, 634, 2137, 634, 2170, 67, 2105, 634, 2217, 67, 2400, 67, 67, 67, 2105, 634, 2704, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r3_96 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat3_96 (by decide +kernel)
private def dat3_128 : Array Nat := #[2105, 2170, 2217, 2170, 2137, 2170, 2170, 1146, 2105, 2234, 2217, 2234, 2234, 2234, 2234, 67, 2105, 2170, 2170, 2170, 2137, 2170, 2170, 67, 2105, 250, 250, 67, 250, 67, 67, 67]
private theorem r3_128 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat3_128 (by decide +kernel)
private def dat3_160 : Array Nat := #[2105, 2170, 2217, 2170, 2137, 2170, 2170, 67, 2105, 2170, 2217, 67, 2400, 67, 67, 67, 2105, 2170, 2170, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r3_160 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat3_160 (by decide +kernel)
private def dat3_192 : Array Nat := #[2105, 634, 2217, 634, 2137, 634, 2170, 67, 2105, 634, 2217, 67, 2234, 67, 67, 67, 2105, 634, 2704, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r3_192 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat3_192 (by decide +kernel)
private def dat3_224 : Array Nat := #[2105, 634, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r3_224 : insertionInterval 8 (reps8[3]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat3_224 (by decide +kernel)
private theorem p3 : familyInterval 8 reps8 reps9 3 4 := singleton_family (join_interval (join_interval (join_interval r3_0 r3_32) (join_interval r3_64 r3_96)) (join_interval (join_interval r3_128 r3_160) (join_interval r3_192 r3_224)))
theorem residual_extension_8_3 : familyInterval 8 reps8 reps9 3 4 := p3
#print axioms residual_extension_8_3
end Erdos151.Order67.ResidualAtlas
