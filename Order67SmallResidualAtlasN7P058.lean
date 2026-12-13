import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat58_0 : Array Nat := #[1225, 1809, 1225, 1258, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r58_0 : insertionInterval 7 (reps7[58]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat58_0 (by decide +kernel)
private def dat58_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r58_32 : insertionInterval 7 (reps7[58]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat58_32 (by decide +kernel)
private def dat58_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r58_64 : insertionInterval 7 (reps7[58]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat58_64 (by decide +kernel)
private def dat58_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r58_96 : insertionInterval 7 (reps7[58]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat58_96 (by decide +kernel)
private theorem p58 : familyInterval 7 reps7 reps8 58 59 := singleton_family (join_interval (join_interval r58_0 r58_32) (join_interval r58_64 r58_96))
theorem residual_extension_7_58 : familyInterval 7 reps7 reps8 58 59 := p58
#print axioms residual_extension_7_58
end Erdos151.Order67.ResidualAtlas
