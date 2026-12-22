import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat113_0 : Array Nat := #[1081, 1842, 1706, 2409827104909530738908, 1434, 4780195437848802439388, 4928307570595963015388, 4873589363402098813012, 1081, 1210, 1210, 1210, 1210, 1210, 1210, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r113_0 : insertionInterval 7 (reps7[113]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat113_0 (by decide +kernel)
private def dat113_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r113_32 : insertionInterval 7 (reps7[113]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat113_32 (by decide +kernel)
private def dat113_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r113_64 : insertionInterval 7 (reps7[113]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat113_64 (by decide +kernel)
private def dat113_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r113_96 : insertionInterval 7 (reps7[113]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat113_96 (by decide +kernel)
private theorem p113 : familyInterval 7 reps7 reps8 113 114 := singleton_family (join_interval (join_interval r113_0 r113_32) (join_interval r113_64 r113_96))
theorem residual_extension_7_113 : familyInterval 7 reps7 reps8 113 114 := p113
#print axioms residual_extension_7_113
end Erdos151.Order67.ResidualAtlas
