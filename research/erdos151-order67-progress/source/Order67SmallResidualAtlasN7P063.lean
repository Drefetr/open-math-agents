import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat63_0 : Array Nat := #[1081, 1585, 1321, 17452432737376191152132, 1113, 1617, 1353, 16881804146559864046212, 1081, 1585, 1321, 17029375847349758231172, 1177, 1681, 1417, 16993092491361823296508, 1081, 1585, 1321, 17176913771142793167492, 1113, 1617, 1353, 17140666435156161661948, 1081, 1585, 1321, 17149889798396962737148, 1248, 1248, 1248, 59]
private theorem r63_0 : insertionInterval 7 (reps7[63]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat63_0 (by decide +kernel)
private def dat63_32 : Array Nat := #[1081, 1585, 378, 378, 1113, 1617, 378, 378, 1081, 1585, 378, 378, 1177, 1681, 378, 59, 1081, 1585, 378, 378, 1113, 1617, 378, 59, 1081, 1585, 378, 59, 1248, 59, 59, 59]
private theorem r63_32 : insertionInterval 7 (reps7[63]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat63_32 (by decide +kernel)
private def dat63_64 : Array Nat := #[1081, 634, 1321, 634, 1113, 634, 1353, 634, 1081, 634, 1321, 634, 1177, 634, 1417, 59, 1081, 634, 1321, 634, 1113, 634, 1353, 59, 1081, 634, 1321, 59, 1248, 59, 59, 59]
private theorem r63_64 : insertionInterval 7 (reps7[63]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat63_64 (by decide +kernel)
private def dat63_96 : Array Nat := #[1081, 634, 378, 378, 1113, 634, 378, 59, 1081, 634, 378, 59, 1177, 59, 59, 59, 1081, 634, 378, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r63_96 : insertionInterval 7 (reps7[63]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat63_96 (by decide +kernel)
private theorem p63 : familyInterval 7 reps7 reps8 63 64 := singleton_family (join_interval (join_interval r63_0 r63_32) (join_interval r63_64 r63_96))
theorem residual_extension_7_63 : familyInterval 7 reps7 reps8 63 64 := p63
#print axioms residual_extension_7_63
end Erdos151.Order67.ResidualAtlas
