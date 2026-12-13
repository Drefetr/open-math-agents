import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat37_0 : Array Nat := #[1081, 1201, 1857, 1857, 1857, 1857, 1857, 1857, 1081, 1201, 1210, 8015156339544657338460, 1210, 8015192359545584754780, 1210, 14971406606533975871564, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r37_0 : insertionInterval 7 (reps7[37]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat37_0 (by decide +kernel)
private def dat37_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r37_32 : insertionInterval 7 (reps7[37]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat37_32 (by decide +kernel)
private def dat37_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r37_64 : insertionInterval 7 (reps7[37]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat37_64 (by decide +kernel)
private def dat37_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r37_96 : insertionInterval 7 (reps7[37]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat37_96 (by decide +kernel)
private theorem p37 : familyInterval 7 reps7 reps8 37 38 := singleton_family (join_interval (join_interval r37_0 r37_32) (join_interval r37_64 r37_96))
theorem residual_extension_7_37 : familyInterval 7 reps7 reps8 37 38 := p37
#print axioms residual_extension_7_37
end Erdos151.Order67.ResidualAtlas
