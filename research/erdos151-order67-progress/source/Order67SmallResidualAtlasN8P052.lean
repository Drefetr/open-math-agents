import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat52_0 : Array Nat := #[2105, 2161, 2345, 2401, 3593, 2257, 3593, 3713, 2105, 3713, 2345, 3713, 3593, 3713, 3593, 3713, 2105, 2161, 2345, 2401, 3593, 2362, 3593, 1690, 2105, 378, 2345, 378, 3593, 250, 3593, 67]
private theorem r52_0 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat52_0 (by decide +kernel)
private def dat52_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r52_32 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat52_32 (by decide +kernel)
private def dat52_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r52_64 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat52_64 (by decide +kernel)
private def dat52_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r52_96 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat52_96 (by decide +kernel)
private def dat52_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r52_128 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat52_128 (by decide +kernel)
private def dat52_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r52_160 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat52_160 (by decide +kernel)
private def dat52_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r52_192 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat52_192 (by decide +kernel)
private def dat52_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r52_224 : insertionInterval 8 (reps8[52]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat52_224 (by decide +kernel)
private theorem p52 : familyInterval 8 reps8 reps9 52 53 := singleton_family (join_interval (join_interval (join_interval r52_0 r52_32) (join_interval r52_64 r52_96)) (join_interval (join_interval r52_128 r52_160) (join_interval r52_192 r52_224)))
theorem residual_extension_8_52 : familyInterval 8 reps8 reps9 52 53 := p52
#print axioms residual_extension_8_52
end Erdos151.Order67.ResidualAtlas
