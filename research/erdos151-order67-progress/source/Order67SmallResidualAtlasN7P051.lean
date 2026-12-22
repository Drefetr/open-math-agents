import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat51_0 : Array Nat := #[1113, 1266, 1954, 1954, 1113, 250, 5619527298763640701052, 250, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r51_0 : insertionInterval 7 (reps7[51]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat51_0 (by decide +kernel)
private def dat51_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r51_32 : insertionInterval 7 (reps7[51]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat51_32 (by decide +kernel)
private def dat51_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r51_64 : insertionInterval 7 (reps7[51]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat51_64 (by decide +kernel)
private def dat51_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r51_96 : insertionInterval 7 (reps7[51]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat51_96 (by decide +kernel)
private theorem p51 : familyInterval 7 reps7 reps8 51 52 := singleton_family (join_interval (join_interval r51_0 r51_32) (join_interval r51_64 r51_96))
theorem residual_extension_7_51 : familyInterval 7 reps7 reps8 51 52 := p51
#print axioms residual_extension_7_51
end Erdos151.Order67.ResidualAtlas
