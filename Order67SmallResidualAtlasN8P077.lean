import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat77_0 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 3593, 442, 2201, 474, 2217, 474, 2201, 474, 3593, 250, 2329, 2385, 2345, 2401, 2329, 2385, 3593, 442, 2329, 474, 2345, 474, 2329, 474, 3593, 67]
private theorem r77_0 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat77_0 (by decide +kernel)
private def dat77_32 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 3593, 442, 2201, 474, 2217, 474, 2201, 474, 3593, 67, 2585, 2641, 3113, 5112608038651957161855108, 2585, 2641, 3593, 67, 2585, 474, 3113, 67, 2585, 67, 67, 67]
private theorem r77_32 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat77_32 (by decide +kernel)
private def dat77_64 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2329, 2385, 2345, 2401, 2329, 2385, 442, 67, 2329, 474, 2345, 67, 2329, 67, 67, 67]
private theorem r77_64 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat77_64 (by decide +kernel)
private def dat77_96 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 3113, 2944, 3113, 67, 2944, 67, 67, 67, 3113, 67, 67, 67, 67, 67, 67, 67]
private theorem r77_96 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat77_96 (by decide +kernel)
private def dat77_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r77_128 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat77_128 (by decide +kernel)
private def dat77_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r77_160 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat77_160 (by decide +kernel)
private def dat77_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r77_192 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat77_192 (by decide +kernel)
private def dat77_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r77_224 : insertionInterval 8 (reps8[77]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat77_224 (by decide +kernel)
private theorem p77 : familyInterval 8 reps8 reps9 77 78 := singleton_family (join_interval (join_interval (join_interval r77_0 r77_32) (join_interval r77_64 r77_96)) (join_interval (join_interval r77_128 r77_160) (join_interval r77_192 r77_224)))
theorem residual_extension_8_77 : familyInterval 8 reps8 reps9 77 78 := p77
#print axioms residual_extension_8_77
end Erdos151.Order67.ResidualAtlas
