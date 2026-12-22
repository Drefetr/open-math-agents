import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat139_0 : Array Nat := #[2329, 2257, 2345, 2273, 2329, 2257, 2842, 498, 2329, 3233, 2345, 3233, 2329, 858, 2842, 378, 2329, 2641, 2345, 1450, 2329, 2641, 2842, 442, 2329, 474, 2345, 474, 2329, 474, 2842, 67]
private theorem r139_0 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat139_0 (by decide +kernel)
private def dat139_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r139_32 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat139_32 (by decide +kernel)
private def dat139_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r139_64 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat139_64 (by decide +kernel)
private def dat139_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r139_96 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat139_96 (by decide +kernel)
private def dat139_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r139_128 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat139_128 (by decide +kernel)
private def dat139_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r139_160 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat139_160 (by decide +kernel)
private def dat139_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r139_192 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat139_192 (by decide +kernel)
private def dat139_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r139_224 : insertionInterval 8 (reps8[139]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat139_224 (by decide +kernel)
private theorem p139 : familyInterval 8 reps8 reps9 139 140 := singleton_family (join_interval (join_interval (join_interval r139_0 r139_32) (join_interval r139_64 r139_96)) (join_interval (join_interval r139_128 r139_160) (join_interval r139_192 r139_224)))
theorem residual_extension_8_139 : familyInterval 8 reps8 reps9 139 140 := p139
#print axioms residual_extension_8_139
end Erdos151.Order67.ResidualAtlas
