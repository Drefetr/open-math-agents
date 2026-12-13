import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat153_0 : Array Nat := #[1081, 1361, 1193, 1506, 1113, 1361, 5656344225721697764452, 14529303712232410975124, 1081, 8008842284069247521892, 1193, 14677415976920998249364, 1561, 1874, 1706, 17442738739180029903348, 1081, 1361, 250, 250, 1113, 1361, 250, 250, 1081, 1394, 250, 250, 1561, 1874, 250, 59]
private theorem r153_0 : insertionInterval 7 (reps7[153]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat153_0 (by decide +kernel)
private def dat153_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1258, 378, 1081, 378, 1193, 378, 1561, 378, 1706, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 1561, 59, 59, 59]
private theorem r153_32 : insertionInterval 7 (reps7[153]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat153_32 (by decide +kernel)
private def dat153_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r153_64 : insertionInterval 7 (reps7[153]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat153_64 (by decide +kernel)
private def dat153_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r153_96 : insertionInterval 7 (reps7[153]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat153_96 (by decide +kernel)
private theorem p153 : familyInterval 7 reps7 reps8 153 154 := singleton_family (join_interval (join_interval r153_0 r153_32) (join_interval r153_64 r153_96))
theorem residual_extension_7_153 : familyInterval 7 reps7 reps8 153 154 := p153
#print axioms residual_extension_7_153
end Erdos151.Order67.ResidualAtlas
