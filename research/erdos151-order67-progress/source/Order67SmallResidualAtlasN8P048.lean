import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat48_0 : Array Nat := #[2105, 2225, 2377, 3233, 2137, 1488285729178052225704044, 2377, 1476673410764931829272652, 2105, 2225, 3233, 3233, 378, 378, 378, 378, 2105, 442, 2377, 442, 2137, 442, 2377, 442, 2105, 442, 2890, 442, 378, 250, 378, 67]
private theorem r48_0 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat48_0 (by decide +kernel)
private def dat48_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r48_32 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat48_32 (by decide +kernel)
private def dat48_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r48_64 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat48_64 (by decide +kernel)
private def dat48_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r48_96 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat48_96 (by decide +kernel)
private def dat48_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r48_128 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat48_128 (by decide +kernel)
private def dat48_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r48_160 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat48_160 (by decide +kernel)
private def dat48_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r48_192 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat48_192 (by decide +kernel)
private def dat48_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r48_224 : insertionInterval 8 (reps8[48]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat48_224 (by decide +kernel)
private theorem p48 : familyInterval 8 reps8 reps9 48 49 := singleton_family (join_interval (join_interval (join_interval r48_0 r48_32) (join_interval r48_64 r48_96)) (join_interval (join_interval r48_128 r48_160) (join_interval r48_192 r48_224)))
theorem residual_extension_8_48 : familyInterval 8 reps8 reps9 48 49 := p48
#print axioms residual_extension_8_48
end Erdos151.Order67.ResidualAtlas
