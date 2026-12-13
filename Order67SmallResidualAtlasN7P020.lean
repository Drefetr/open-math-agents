import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat20_0 : Array Nat := #[1177, 1377, 1377, 1377, 1177, 4780740091930759180660, 1690, 1890, 1177, 1690, 7289494893417995635060, 1890, 1177, 1690, 1690, 1690, 1377, 1377, 1377, 1377, 1146, 1890, 1690, 1890, 1146, 1690, 1890, 1890, 250, 250, 250, 59]
private theorem r20_0 : insertionInterval 7 (reps7[20]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat20_0 (by decide +kernel)
private def dat20_32 : Array Nat := #[1177, 1146, 1146, 378, 1177, 1690, 1690, 378, 1177, 1690, 1690, 378, 1177, 1690, 1690, 59, 1146, 1146, 1146, 378, 1146, 1146, 1690, 59, 1146, 1690, 1146, 59, 250, 59, 59, 59]
private theorem r20_32 : insertionInterval 7 (reps7[20]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat20_32 (by decide +kernel)
private def dat20_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r20_64 : insertionInterval 7 (reps7[20]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat20_64 (by decide +kernel)
private def dat20_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r20_96 : insertionInterval 7 (reps7[20]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat20_96 (by decide +kernel)
private theorem p20 : familyInterval 7 reps7 reps8 20 21 := singleton_family (join_interval (join_interval r20_0 r20_32) (join_interval r20_64 r20_96))
theorem residual_extension_7_20 : familyInterval 7 reps7 reps8 20 21 := p20
#print axioms residual_extension_7_20
end Erdos151.Order67.ResidualAtlas
