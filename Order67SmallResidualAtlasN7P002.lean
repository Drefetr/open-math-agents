import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat2_0 : Array Nat := #[1081, 1921, 1921, 1921, 1113, 1921, 1921, 1921, 1081, 1921, 1921, 1921, 1921, 1921, 1921, 1921, 1081, 9503068294204114382948, 1146, 2953294767775159134884, 1113, 9786217167900057346716, 1146, 4910880885064957893084, 1081, 9942978454997948244636, 1146, 7272066228830484503004, 1248, 1248, 1248, 59]
private theorem r2_0 : insertionInterval 7 (reps7[2]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat2_0 (by decide +kernel)
private def dat2_32 : Array Nat := #[1081, 1146, 1146, 1146, 1113, 12138177037302051709100, 12113898105356726468940, 4920099894245587622076, 1081, 1146, 1146, 378, 12132239014839083696516, 12167576089267302105644, 12112283143708389573188, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r2_32 : insertionInterval 7 (reps7[2]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat2_32 (by decide +kernel)
private def dat2_64 : Array Nat := #[1081, 1146, 1146, 1146, 1113, 1146, 1146, 634, 1081, 14646898193862334947500, 14622076586925776601420, 7290504247282458892476, 14631196376171069145476, 14675720793871343485484, 14620461625341848486468, 59, 1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 1248, 59, 59, 59]
private theorem r2_64 : insertionInterval 7 (reps7[2]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat2_64 (by decide +kernel)
private def dat2_96 : Array Nat := #[1081, 1146, 1146, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1146, 59, 14934053600591347744988, 59, 59, 59, 1081, 1146, 1146, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r2_96 : insertionInterval 7 (reps7[2]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat2_96 (by decide +kernel)
private theorem p2 : familyInterval 7 reps7 reps8 2 3 := singleton_family (join_interval (join_interval r2_0 r2_32) (join_interval r2_64 r2_96))
theorem residual_extension_7_2 : familyInterval 7 reps7 reps8 2 3 := p2
#print axioms residual_extension_7_2
end Erdos151.Order67.ResidualAtlas
