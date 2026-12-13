import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat117_0 : Array Nat := #[2105, 2225, 2633, 3233, 2329, 3265, 2633, 3265, 2105, 2225, 2825, 3233, 2329, 3250, 2825, 858, 2105, 2362, 2633, 2890, 2329, 2842, 2633, 2890, 2105, 2362, 2825, 250, 2329, 2362, 2825, 67]
private theorem r117_0 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat117_0 (by decide +kernel)
private def dat117_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r117_32 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat117_32 (by decide +kernel)
private def dat117_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r117_64 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat117_64 (by decide +kernel)
private def dat117_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r117_96 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat117_96 (by decide +kernel)
private def dat117_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r117_128 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat117_128 (by decide +kernel)
private def dat117_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r117_160 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat117_160 (by decide +kernel)
private def dat117_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r117_192 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat117_192 (by decide +kernel)
private def dat117_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r117_224 : insertionInterval 8 (reps8[117]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat117_224 (by decide +kernel)
private theorem p117 : familyInterval 8 reps8 reps9 117 118 := singleton_family (join_interval (join_interval (join_interval r117_0 r117_32) (join_interval r117_64 r117_96)) (join_interval (join_interval r117_128 r117_160) (join_interval r117_192 r117_224)))
theorem residual_extension_8_117 : familyInterval 8 reps8 reps9 117 118 := p117
#print axioms residual_extension_8_117
end Erdos151.Order67.ResidualAtlas
