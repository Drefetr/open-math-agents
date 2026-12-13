import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat116_0 : Array Nat := #[1081, 1890, 1386, 1890, 1177, 14510779138132921029172, 1482, 14510924934474259038764, 1081, 8017421641361401059524, 378, 378, 1177, 14657250976000932579692, 378, 378, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r116_0 : insertionInterval 7 (reps7[116]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat116_0 (by decide +kernel)
private def dat116_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r116_32 : insertionInterval 7 (reps7[116]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat116_32 (by decide +kernel)
private def dat116_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r116_64 : insertionInterval 7 (reps7[116]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat116_64 (by decide +kernel)
private def dat116_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r116_96 : insertionInterval 7 (reps7[116]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat116_96 (by decide +kernel)
private theorem p116 : familyInterval 7 reps7 reps8 116 117 := singleton_family (join_interval (join_interval r116_0 r116_32) (join_interval r116_64 r116_96))
theorem residual_extension_7_116 : familyInterval 7 reps7 reps8 116 117 := p116
#print axioms residual_extension_7_116
end Erdos151.Order67.ResidualAtlas
