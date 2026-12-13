import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat71_0 : Array Nat := #[1081, 1201, 1353, 3154510673427250783276, 1353, 5515693774124587983916, 1353, 4928308098911291773388, 1081, 1201, 1338, 1714, 1338, 1714, 378, 378, 1081, 1338, 1353, 9650602524187433832636, 1353, 9798140447980092756156, 1353, 9752826496227743008860, 1081, 1338, 1338, 1338, 1338, 1338, 378, 59]
private theorem r71_0 : insertionInterval 7 (reps7[71]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat71_0 (by decide +kernel)
private def dat71_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r71_32 : insertionInterval 7 (reps7[71]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat71_32 (by decide +kernel)
private def dat71_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r71_64 : insertionInterval 7 (reps7[71]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat71_64 (by decide +kernel)
private def dat71_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r71_96 : insertionInterval 7 (reps7[71]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat71_96 (by decide +kernel)
private theorem p71 : familyInterval 7 reps7 reps8 71 72 := singleton_family (join_interval (join_interval r71_0 r71_32) (join_interval r71_64 r71_96))
theorem residual_extension_7_71 : familyInterval 7 reps7 reps8 71 72 := p71
#print axioms residual_extension_7_71
end Erdos151.Order67.ResidualAtlas
