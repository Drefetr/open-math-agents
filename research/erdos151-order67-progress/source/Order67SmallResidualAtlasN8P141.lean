import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat141_0 : Array Nat := #[2105, 2849, 3209, 2849, 2137, 2881, 3209, 2881, 2105, 2849, 3209, 2849, 3097, 2945, 3209, 2945, 2105, 2849, 2849, 2849, 2137, 2881, 2881, 2881, 2105, 2849, 2849, 2849, 3097, 2272, 2272, 67]
private theorem r141_0 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat141_0 (by decide +kernel)
private def dat141_32 : Array Nat := #[2105, 2170, 3209, 378, 2137, 3162, 3209, 378, 2105, 3130, 3209, 378, 3097, 3130, 3209, 67, 2105, 2170, 2170, 378, 2137, 2170, 2170, 67, 2105, 2170, 2170, 67, 3097, 67, 67, 67]
private theorem r141_32 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat141_32 (by decide +kernel)
private def dat141_64 : Array Nat := #[2105, 2170, 3209, 634, 2137, 3162, 3209, 634, 2105, 3130, 3209, 634, 3097, 3130, 3209, 67, 2105, 2170, 2170, 634, 2137, 2170, 2170, 67, 2105, 2170, 2170, 67, 3097, 67, 67, 67]
private theorem r141_64 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat141_64 (by decide +kernel)
private def dat141_96 : Array Nat := #[2105, 2170, 3209, 378, 2137, 3162, 3209, 67, 2105, 3130, 3209, 67, 3097, 67, 67, 67, 2105, 2170, 2170, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r141_96 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat141_96 (by decide +kernel)
private def dat141_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r141_128 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat141_128 (by decide +kernel)
private def dat141_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r141_160 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat141_160 (by decide +kernel)
private def dat141_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r141_192 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat141_192 (by decide +kernel)
private def dat141_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r141_224 : insertionInterval 8 (reps8[141]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat141_224 (by decide +kernel)
private theorem p141 : familyInterval 8 reps8 reps9 141 142 := singleton_family (join_interval (join_interval (join_interval r141_0 r141_32) (join_interval r141_64 r141_96)) (join_interval (join_interval r141_128 r141_160) (join_interval r141_192 r141_224)))
theorem residual_extension_8_141 : familyInterval 8 reps8 reps9 141 142 := p141
#print axioms residual_extension_8_141
end Erdos151.Order67.ResidualAtlas
