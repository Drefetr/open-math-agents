import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat90_0 : Array Nat := #[1081, 1681, 1321, 14943680044245490107236, 1113, 1681, 1353, 14529844276131104064316, 1081, 1681, 1321, 14677415976920998249276, 1177, 1681, 14631411705627764360340, 17442738739180029903332, 1081, 14805329331749259840116, 1321, 14824953900714033185068, 1113, 1746, 1353, 17451959859417448481212, 1081, 1714, 1321, 17452534068369953948092, 1248, 1248, 1248, 59]
private theorem r90_0 : insertionInterval 7 (reps7[90]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat90_0 (by decide +kernel)
private def dat90_32 : Array Nat := #[1081, 1681, 378, 378, 1113, 1681, 378, 378, 1081, 1681, 378, 378, 1177, 1681, 378, 59, 1081, 1714, 378, 378, 1113, 1746, 378, 59, 1081, 1714, 378, 59, 1248, 59, 59, 59]
private theorem r90_32 : insertionInterval 7 (reps7[90]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat90_32 (by decide +kernel)
private def dat90_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_64 : insertionInterval 7 (reps7[90]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat90_64 (by decide +kernel)
private def dat90_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r90_96 : insertionInterval 7 (reps7[90]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat90_96 (by decide +kernel)
private theorem p90 : familyInterval 7 reps7 reps8 90 91 := singleton_family (join_interval (join_interval r90_0 r90_32) (join_interval r90_64 r90_96))
theorem residual_extension_7_90 : familyInterval 7 reps7 reps8 90 91 := p90
#print axioms residual_extension_7_90
end Erdos151.Order67.ResidualAtlas
