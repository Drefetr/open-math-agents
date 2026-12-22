import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat121_0 : Array Nat := #[2137, 2257, 2345, 3233, 2137, 2257, 3265, 3265, 2329, 3233, 2345, 3233, 2329, 2514, 378, 378, 2137, 474, 2345, 474, 2137, 474, 826, 442, 2329, 474, 2345, 474, 2329, 474, 378, 67]
private theorem r121_0 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat121_0 (by decide +kernel)
private def dat121_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_32 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat121_32 (by decide +kernel)
private def dat121_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r121_64 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat121_64 (by decide +kernel)
private def dat121_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_96 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat121_96 (by decide +kernel)
private def dat121_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r121_128 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat121_128 (by decide +kernel)
private def dat121_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_160 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat121_160 (by decide +kernel)
private def dat121_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r121_192 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat121_192 (by decide +kernel)
private def dat121_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r121_224 : insertionInterval 8 (reps8[121]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat121_224 (by decide +kernel)
private theorem p121 : familyInterval 8 reps8 reps9 121 122 := singleton_family (join_interval (join_interval (join_interval r121_0 r121_32) (join_interval r121_64 r121_96)) (join_interval (join_interval r121_128 r121_160) (join_interval r121_192 r121_224)))
theorem residual_extension_8_121 : familyInterval 8 reps8 reps9 121 122 := p121
#print axioms residual_extension_8_121
end Erdos151.Order67.ResidualAtlas
