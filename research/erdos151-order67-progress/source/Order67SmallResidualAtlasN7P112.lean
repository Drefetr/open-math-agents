import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat112_0 : Array Nat := #[1193, 1201, 1193, 1706, 1353, 1361, 1353, 1866, 1193, 1201, 1193, 1706, 1210, 1714, 1706, 1706, 1353, 1361, 1353, 1866, 1353, 1361, 1353, 1866, 1210, 474, 474, 474, 250, 250, 250, 59]
private theorem r112_0 : insertionInterval 7 (reps7[112]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat112_0 (by decide +kernel)
private def dat112_32 : Array Nat := #[1193, 1201, 1193, 1706, 442, 442, 442, 442, 1193, 1201, 1193, 1706, 378, 378, 378, 59, 1210, 1714, 1706, 1706, 442, 442, 442, 59, 1210, 474, 474, 59, 250, 59, 59, 59]
private theorem r112_32 : insertionInterval 7 (reps7[112]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat112_32 (by decide +kernel)
private def dat112_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_64 : insertionInterval 7 (reps7[112]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat112_64 (by decide +kernel)
private def dat112_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r112_96 : insertionInterval 7 (reps7[112]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat112_96 (by decide +kernel)
private theorem p112 : familyInterval 7 reps7 reps8 112 113 := singleton_family (join_interval (join_interval r112_0 r112_32) (join_interval r112_64 r112_96))
theorem residual_extension_7_112 : familyInterval 7 reps7 reps8 112 113 := p112
#print axioms residual_extension_7_112
end Erdos151.Order67.ResidualAtlas
