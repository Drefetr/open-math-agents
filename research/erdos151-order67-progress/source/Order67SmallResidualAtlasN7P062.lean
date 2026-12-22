import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat62_0 : Array Nat := #[1081, 1201, 1801, 14942552736413999301244, 1113, 1233, 1801, 14927597972550345884068, 1081, 1201, 1801, 14936821203849743761828, 1801, 14934053468649952381444, 1801, 17461653857619272040652, 1081, 250, 1801, 250, 1113, 250, 1801, 250, 1081, 250, 1801, 250, 1801, 250, 1801, 59]
private theorem r62_0 : insertionInterval 7 (reps7[62]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat62_0 (by decide +kernel)
private def dat62_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r62_32 : insertionInterval 7 (reps7[62]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat62_32 (by decide +kernel)
private def dat62_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r62_64 : insertionInterval 7 (reps7[62]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat62_64 (by decide +kernel)
private def dat62_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r62_96 : insertionInterval 7 (reps7[62]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat62_96 (by decide +kernel)
private theorem p62 : familyInterval 7 reps7 reps8 62 63 := singleton_family (join_interval (join_interval r62_0 r62_32) (join_interval r62_64 r62_96))
theorem residual_extension_7_62 : familyInterval 7 reps7 reps8 62 63 := p62
#print axioms residual_extension_7_62
end Erdos151.Order67.ResidualAtlas
