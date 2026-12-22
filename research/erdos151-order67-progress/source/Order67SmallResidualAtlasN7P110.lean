import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat110_0 : Array Nat := #[1177, 1490, 1450, 1890, 1177, 1490, 442, 442, 1177, 474, 1450, 474, 1177, 474, 442, 378, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r110_0 : insertionInterval 7 (reps7[110]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat110_0 (by decide +kernel)
private def dat110_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r110_32 : insertionInterval 7 (reps7[110]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat110_32 (by decide +kernel)
private def dat110_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r110_64 : insertionInterval 7 (reps7[110]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat110_64 (by decide +kernel)
private def dat110_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r110_96 : insertionInterval 7 (reps7[110]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat110_96 (by decide +kernel)
private theorem p110 : familyInterval 7 reps7 reps8 110 111 := singleton_family (join_interval (join_interval r110_0 r110_32) (join_interval r110_64 r110_96))
theorem residual_extension_7_110 : familyInterval 7 reps7 reps8 110 111 := p110
#print axioms residual_extension_7_110
end Erdos151.Order67.ResidualAtlas
