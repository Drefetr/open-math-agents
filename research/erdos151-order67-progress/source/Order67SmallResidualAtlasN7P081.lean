import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat81_0 : Array Nat := #[1081, 1714, 1353, 1986, 1353, 1490, 1353, 1986, 1081, 1714, 1338, 1714, 378, 378, 378, 378, 1081, 1338, 1353, 474, 1353, 1338, 1353, 474, 1081, 1338, 1338, 1338, 378, 250, 378, 59]
private theorem r81_0 : insertionInterval 7 (reps7[81]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat81_0 (by decide +kernel)
private def dat81_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r81_32 : insertionInterval 7 (reps7[81]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat81_32 (by decide +kernel)
private def dat81_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r81_64 : insertionInterval 7 (reps7[81]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat81_64 (by decide +kernel)
private def dat81_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r81_96 : insertionInterval 7 (reps7[81]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat81_96 (by decide +kernel)
private theorem p81 : familyInterval 7 reps7 reps8 81 82 := singleton_family (join_interval (join_interval r81_0 r81_32) (join_interval r81_64 r81_96))
theorem residual_extension_7_81 : familyInterval 7 reps7 reps8 81 82 := p81
#print axioms residual_extension_7_81
end Erdos151.Order67.ResidualAtlas
