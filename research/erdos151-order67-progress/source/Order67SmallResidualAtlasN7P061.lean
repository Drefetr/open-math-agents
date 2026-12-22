import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat61_0 : Array Nat := #[1801, 1233, 1801, 1249, 1801, 1233, 1801, 14924008769673310640580, 1801, 1818, 1801, 1834, 1801, 1818, 1801, 1818, 1801, 1818, 1801, 1834, 1801, 1818, 1801, 1818, 1801, 250, 1801, 250, 1801, 250, 1801, 59]
private theorem r61_0 : insertionInterval 7 (reps7[61]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat61_0 (by decide +kernel)
private def dat61_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r61_32 : insertionInterval 7 (reps7[61]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat61_32 (by decide +kernel)
private def dat61_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r61_64 : insertionInterval 7 (reps7[61]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat61_64 (by decide +kernel)
private def dat61_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r61_96 : insertionInterval 7 (reps7[61]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat61_96 (by decide +kernel)
private theorem p61 : familyInterval 7 reps7 reps8 61 62 := singleton_family (join_interval (join_interval r61_0 r61_32) (join_interval r61_64 r61_96))
theorem residual_extension_7_61 : familyInterval 7 reps7 reps8 61 62 := p61
#print axioms residual_extension_7_61
end Erdos151.Order67.ResidualAtlas
