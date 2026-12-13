import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat10_0 : Array Nat := #[1113, 1825, 1129, 1825, 1113, 5610810590482845411364, 1242, 15247537913300768555036, 1177, 1825, 1825, 1825, 1177, 7434228007576137638300, 7877964996608643924964, 17029375847349758231228, 1113, 1825, 1129, 1825, 1113, 9795408997211775705844, 250, 250, 1825, 1825, 1825, 1825, 9944143893892683533204, 9955549965247053304916, 250, 59]
private theorem r10_0 : insertionInterval 7 (reps7[10]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat10_0 (by decide +kernel)
private def dat10_32 : Array Nat := #[1113, 1242, 1129, 12408910357739637742324, 1113, 1242, 1242, 378, 1177, 1242, 12304714918465119060692, 12867338099126591163476, 1177, 1242, 1242, 59, 1113, 1242, 1129, 10247959409150415475636, 1113, 1242, 250, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r10_32 : insertionInterval 7 (reps7[10]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat10_32 (by decide +kernel)
private def dat10_64 : Array Nat := #[1113, 1242, 1129, 1242, 1113, 1242, 1242, 1242, 1177, 1242, 1242, 730, 1177, 1242, 1242, 59, 1113, 14803771368302904353036, 1129, 10395497333039709688204, 1113, 1242, 250, 59, 14788204526655195087252, 14823868682735278625340, 14823870925738999349812, 59, 14823873036801325171188, 59, 59, 59]
private theorem r10_64 : insertionInterval 7 (reps7[10]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat10_64 (by decide +kernel)
private def dat10_96 : Array Nat := #[1113, 1242, 1129, 1242, 1113, 1242, 1242, 59, 1177, 1242, 1242, 59, 1177, 59, 59, 59, 1113, 1242, 1129, 59, 1113, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r10_96 : insertionInterval 7 (reps7[10]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat10_96 (by decide +kernel)
private theorem p10 : familyInterval 7 reps7 reps8 10 11 := singleton_family (join_interval (join_interval r10_0 r10_32) (join_interval r10_64 r10_96))
theorem residual_extension_7_10 : familyInterval 7 reps7 reps8 10 11 := p10
#print axioms residual_extension_7_10
end Erdos151.Order67.ResidualAtlas
