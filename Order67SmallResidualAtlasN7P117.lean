import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat117_0 : Array Nat := #[1081, 1714, 1353, 1890, 1177, 14510781381136641753660, 1353, 14473972898977633436228, 1081, 1714, 378, 378, 1177, 1714, 378, 378, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r117_0 : insertionInterval 7 (reps7[117]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat117_0 (by decide +kernel)
private def dat117_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r117_32 : insertionInterval 7 (reps7[117]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat117_32 (by decide +kernel)
private def dat117_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r117_64 : insertionInterval 7 (reps7[117]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat117_64 (by decide +kernel)
private def dat117_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r117_96 : insertionInterval 7 (reps7[117]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat117_96 (by decide +kernel)
private theorem p117 : familyInterval 7 reps7 reps8 117 118 := singleton_family (join_interval (join_interval r117_0 r117_32) (join_interval r117_64 r117_96))
theorem residual_extension_7_117 : familyInterval 7 reps7 reps8 117 118 := p117
#print axioms residual_extension_7_117
end Erdos151.Order67.ResidualAtlas
