import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat98_0 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 3361, 2217, 3361, 2201, 730, 442, 250, 2329, 2641, 2345, 3169, 2329, 2641, 442, 442, 2329, 3361, 2345, 3361, 2329, 730, 442, 67]
private theorem r98_0 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat98_0 (by decide +kernel)
private def dat98_32 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2585, 2641, 3169, 3169, 2585, 2641, 442, 67, 2585, 474, 1506, 67, 2585, 67, 67, 67]
private theorem r98_32 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat98_32 (by decide +kernel)
private def dat98_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_64 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat98_64 (by decide +kernel)
private def dat98_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_96 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat98_96 (by decide +kernel)
private def dat98_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r98_128 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat98_128 (by decide +kernel)
private def dat98_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r98_160 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat98_160 (by decide +kernel)
private def dat98_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_192 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat98_192 (by decide +kernel)
private def dat98_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r98_224 : insertionInterval 8 (reps8[98]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat98_224 (by decide +kernel)
private theorem p98 : familyInterval 8 reps8 reps9 98 99 := singleton_family (join_interval (join_interval (join_interval r98_0 r98_32) (join_interval r98_64 r98_96)) (join_interval (join_interval r98_128 r98_160) (join_interval r98_192 r98_224)))
theorem residual_extension_8_98 : familyInterval 8 reps8 reps9 98 99 := p98
#print axioms residual_extension_8_98
end Erdos151.Order67.ResidualAtlas
