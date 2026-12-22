import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat99_0 : Array Nat := #[2105, 2353, 2217, 4460305845239584905701532, 2137, 3153, 2249, 3719675983036010464905412, 2105, 2353, 2217, 4358938252042712039725148, 2697, 3345, 2697, 5114787098294847860146252, 2105, 2353, 250, 250, 2137, 3153, 250, 250, 2105, 2353, 250, 250, 3345, 3345, 250, 67]
private theorem r99_0 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat99_0 (by decide +kernel)
private def dat99_32 : Array Nat := #[2105, 3153, 2217, 2282, 2137, 3153, 2249, 2762, 2105, 378, 2217, 378, 2697, 378, 2697, 67, 2105, 3153, 250, 250, 2137, 3153, 250, 67, 2105, 378, 250, 67, 2730, 67, 67, 67]
private theorem r99_32 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat99_32 (by decide +kernel)
private def dat99_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r99_64 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat99_64 (by decide +kernel)
private def dat99_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r99_96 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat99_96 (by decide +kernel)
private def dat99_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r99_128 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat99_128 (by decide +kernel)
private def dat99_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r99_160 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat99_160 (by decide +kernel)
private def dat99_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r99_192 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat99_192 (by decide +kernel)
private def dat99_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r99_224 : insertionInterval 8 (reps8[99]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat99_224 (by decide +kernel)
private theorem p99 : familyInterval 8 reps8 reps9 99 100 := singleton_family (join_interval (join_interval (join_interval r99_0 r99_32) (join_interval r99_64 r99_96)) (join_interval (join_interval r99_128 r99_160) (join_interval r99_192 r99_224)))
theorem residual_extension_8_99 : familyInterval 8 reps8 reps9 99 100 := p99
#print axioms residual_extension_8_99
end Erdos151.Order67.ResidualAtlas
