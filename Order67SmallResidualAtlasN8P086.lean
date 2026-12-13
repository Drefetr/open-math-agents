import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat86_0 : Array Nat := #[2105, 2353, 2217, 3265, 2137, 2833, 2249, 3265, 2105, 2353, 2217, 4359408529192389563160668, 2585, 2833, 4350231829902379321491580, 5114787098294847860146236, 2105, 2353, 250, 250, 2137, 2833, 250, 250, 2105, 2353, 250, 250, 2585, 2833, 250, 67]
private theorem r86_0 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat86_0 (by decide +kernel)
private def dat86_32 : Array Nat := #[2105, 3265, 2217, 3265, 2137, 3265, 2249, 3265, 2105, 378, 2217, 378, 2585, 378, 4439938907074969359384612, 67, 2105, 2170, 250, 250, 2137, 826, 250, 67, 2105, 378, 250, 67, 2585, 67, 67, 67]
private theorem r86_32 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat86_32 (by decide +kernel)
private def dat86_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r86_64 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat86_64 (by decide +kernel)
private def dat86_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r86_96 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat86_96 (by decide +kernel)
private def dat86_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r86_128 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat86_128 (by decide +kernel)
private def dat86_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r86_160 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat86_160 (by decide +kernel)
private def dat86_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r86_192 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat86_192 (by decide +kernel)
private def dat86_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r86_224 : insertionInterval 8 (reps8[86]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat86_224 (by decide +kernel)
private theorem p86 : familyInterval 8 reps8 reps9 86 87 := singleton_family (join_interval (join_interval (join_interval r86_0 r86_32) (join_interval r86_64 r86_96)) (join_interval (join_interval r86_128 r86_160) (join_interval r86_192 r86_224)))
theorem residual_extension_8_86 : familyInterval 8 reps8 reps9 86 87 := p86
#print axioms residual_extension_8_86
end Erdos151.Order67.ResidualAtlas
