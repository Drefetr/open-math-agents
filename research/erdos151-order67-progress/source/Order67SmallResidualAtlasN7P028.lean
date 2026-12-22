import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat28_0 : Array Nat := #[1081, 1714, 1386, 1986, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r28_0 : insertionInterval 7 (reps7[28]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat28_0 (by decide +kernel)
private def dat28_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r28_32 : insertionInterval 7 (reps7[28]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat28_32 (by decide +kernel)
private def dat28_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r28_64 : insertionInterval 7 (reps7[28]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat28_64 (by decide +kernel)
private def dat28_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r28_96 : insertionInterval 7 (reps7[28]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat28_96 (by decide +kernel)
private theorem p28 : familyInterval 7 reps7 reps8 28 29 := singleton_family (join_interval (join_interval r28_0 r28_32) (join_interval r28_64 r28_96))
theorem residual_extension_7_28 : familyInterval 7 reps7 reps8 28 29 := p28
#print axioms residual_extension_7_28
end Erdos151.Order67.ResidualAtlas
