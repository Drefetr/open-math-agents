import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat50_0 : Array Nat := #[2137, 2257, 2153, 2273, 2137, 2257, 378, 378, 2329, 3233, 2345, 3233, 2329, 4470181342038518642251900, 378, 378, 2137, 474, 2153, 474, 2137, 474, 378, 250, 2329, 474, 2345, 474, 2329, 474, 378, 67]
private theorem r50_0 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat50_0 (by decide +kernel)
private def dat50_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r50_32 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat50_32 (by decide +kernel)
private def dat50_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r50_64 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat50_64 (by decide +kernel)
private def dat50_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r50_96 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat50_96 (by decide +kernel)
private def dat50_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r50_128 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat50_128 (by decide +kernel)
private def dat50_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r50_160 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat50_160 (by decide +kernel)
private def dat50_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r50_192 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat50_192 (by decide +kernel)
private def dat50_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r50_224 : insertionInterval 8 (reps8[50]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat50_224 (by decide +kernel)
private theorem p50 : familyInterval 8 reps8 reps9 50 51 := singleton_family (join_interval (join_interval (join_interval r50_0 r50_32) (join_interval r50_64 r50_96)) (join_interval (join_interval r50_128 r50_160) (join_interval r50_192 r50_224)))
theorem residual_extension_8_50 : familyInterval 8 reps8 reps9 50 51 := p50
#print axioms residual_extension_8_50
end Erdos151.Order67.ResidualAtlas
