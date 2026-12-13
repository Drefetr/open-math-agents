import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat31_0 : Array Nat := #[1081, 1266, 1954, 1954, 1113, 1986, 1986, 1986, 1081, 1954, 1954, 1954, 1338, 1954, 1954, 1954, 1081, 250, 1146, 250, 1113, 250, 1370, 250, 1081, 250, 1338, 250, 1338, 250, 1338, 59]
private theorem r31_0 : insertionInterval 7 (reps7[31]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat31_0 (by decide +kernel)
private def dat31_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r31_32 : insertionInterval 7 (reps7[31]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat31_32 (by decide +kernel)
private def dat31_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r31_64 : insertionInterval 7 (reps7[31]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat31_64 (by decide +kernel)
private def dat31_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r31_96 : insertionInterval 7 (reps7[31]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat31_96 (by decide +kernel)
private theorem p31 : familyInterval 7 reps7 reps8 31 32 := singleton_family (join_interval (join_interval r31_0 r31_32) (join_interval r31_64 r31_96))
theorem residual_extension_7_31 : familyInterval 7 reps7 reps8 31 32 := p31
#print axioms residual_extension_7_31
end Erdos151.Order67.ResidualAtlas
