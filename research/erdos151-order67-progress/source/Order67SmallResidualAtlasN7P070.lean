import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat70_0 : Array Nat := #[1081, 1650, 3295162311947163241612, 3154510673427250783196, 1113, 5515723328997260075956, 4928313903782947392036, 4919525551290244078044, 1081, 8015257010279675404676, 7289494893417995634980, 8015703105236539414884, 1338, 14657236198014899458604, 14620387737063232012868, 14675146584918852763932, 1081, 1146, 1146, 1146, 1113, 1370, 1370, 442, 1081, 1146, 1146, 250, 1338, 1338, 1338, 59]
private theorem r70_0 : insertionInterval 7 (reps7[70]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat70_0 (by decide +kernel)
private def dat70_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r70_32 : insertionInterval 7 (reps7[70]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat70_32 (by decide +kernel)
private def dat70_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r70_64 : insertionInterval 7 (reps7[70]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat70_64 (by decide +kernel)
private def dat70_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r70_96 : insertionInterval 7 (reps7[70]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat70_96 (by decide +kernel)
private theorem p70 : familyInterval 7 reps7 reps8 70 71 := singleton_family (join_interval (join_interval r70_0 r70_32) (join_interval r70_64 r70_96))
theorem residual_extension_7_70 : familyInterval 7 reps7 reps8 70 71 := p70
#print axioms residual_extension_7_70
end Erdos151.Order67.ResidualAtlas
