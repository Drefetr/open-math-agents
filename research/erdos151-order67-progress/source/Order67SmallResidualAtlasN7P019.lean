import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat19_0 : Array Nat := #[1081, 1986, 1386, 1986, 1242, 1986, 1986, 1986, 1081, 7141921081565807423836, 1386, 1986, 1242, 1986, 1986, 1986, 1081, 1146, 1386, 1386, 250, 250, 250, 250, 1081, 7729369166152676221252, 1386, 1386, 250, 250, 250, 59]
private theorem r19_0 : insertionInterval 7 (reps7[19]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat19_0 (by decide +kernel)
private def dat19_32 : Array Nat := #[1081, 1146, 378, 378, 1242, 1242, 378, 378, 1081, 7876909332955095114052, 378, 378, 1242, 1242, 378, 59, 1081, 1416, 378, 1416, 250, 1416, 250, 59, 1081, 1416, 378, 59, 250, 59, 59, 59]
private theorem r19_32 : insertionInterval 7 (reps7[19]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat19_32 (by decide +kernel)
private def dat19_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r19_64 : insertionInterval 7 (reps7[19]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat19_64 (by decide +kernel)
private def dat19_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r19_96 : insertionInterval 7 (reps7[19]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat19_96 (by decide +kernel)
private theorem p19 : familyInterval 7 reps7 reps8 19 20 := singleton_family (join_interval (join_interval r19_0 r19_32) (join_interval r19_64 r19_96))
theorem residual_extension_7_19 : familyInterval 7 reps7 reps8 19 20 := p19
#print axioms residual_extension_7_19
end Erdos151.Order67.ResidualAtlas
