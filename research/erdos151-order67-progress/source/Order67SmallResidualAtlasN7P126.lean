import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat126_0 : Array Nat := #[1177, 1617, 1321, 1890, 1177, 1617, 1450, 1746, 1177, 1450, 1321, 1450, 1177, 1746, 1450, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r126_0 : insertionInterval 7 (reps7[126]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat126_0 (by decide +kernel)
private def dat126_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r126_32 : insertionInterval 7 (reps7[126]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat126_32 (by decide +kernel)
private def dat126_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r126_64 : insertionInterval 7 (reps7[126]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat126_64 (by decide +kernel)
private def dat126_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r126_96 : insertionInterval 7 (reps7[126]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat126_96 (by decide +kernel)
private theorem p126 : familyInterval 7 reps7 reps8 126 127 := singleton_family (join_interval (join_interval r126_0 r126_32) (join_interval r126_64 r126_96))
theorem residual_extension_7_126 : familyInterval 7 reps7 reps8 126 127 := p126
#print axioms residual_extension_7_126
end Erdos151.Order67.ResidualAtlas
