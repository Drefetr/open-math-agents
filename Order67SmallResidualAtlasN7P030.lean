import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat30_0 : Array Nat := #[1081, 1394, 1954, 1954, 1113, 5517990609934815367748, 12157132661813842936084, 12157132661813842936092, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r30_0 : insertionInterval 7 (reps7[30]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat30_0 (by decide +kernel)
private def dat30_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r30_32 : insertionInterval 7 (reps7[30]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat30_32 (by decide +kernel)
private def dat30_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r30_64 : insertionInterval 7 (reps7[30]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat30_64 (by decide +kernel)
private def dat30_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r30_96 : insertionInterval 7 (reps7[30]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat30_96 (by decide +kernel)
private theorem p30 : familyInterval 7 reps7 reps8 30 31 := singleton_family (join_interval (join_interval r30_0 r30_32) (join_interval r30_64 r30_96))
theorem residual_extension_7_30 : familyInterval 7 reps7 reps8 30 31 := p30
#print axioms residual_extension_7_30
end Erdos151.Order67.ResidualAtlas
