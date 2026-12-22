import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat39_0 : Array Nat := #[1081, 1458, 1834, 1986, 1242, 1986, 1866, 1986, 1081, 1458, 1210, 1458, 250, 250, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r39_0 : insertionInterval 7 (reps7[39]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat39_0 (by decide +kernel)
private def dat39_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r39_32 : insertionInterval 7 (reps7[39]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat39_32 (by decide +kernel)
private def dat39_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r39_64 : insertionInterval 7 (reps7[39]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat39_64 (by decide +kernel)
private def dat39_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r39_96 : insertionInterval 7 (reps7[39]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat39_96 (by decide +kernel)
private theorem p39 : familyInterval 7 reps7 reps8 39 40 := singleton_family (join_interval (join_interval r39_0 r39_32) (join_interval r39_64 r39_96))
theorem residual_extension_7_39 : familyInterval 7 reps7 reps8 39 40 := p39
#print axioms residual_extension_7_39
end Erdos151.Order67.ResidualAtlas
