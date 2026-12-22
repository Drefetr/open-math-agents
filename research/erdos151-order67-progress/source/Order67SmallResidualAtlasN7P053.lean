import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat53_0 : Array Nat := #[1081, 14215634944355065705356, 1193, 14316486724816215943772, 1113, 5610303143324751014628, 5620066806581415283484, 5619355907436547054252, 1081, 7972024564917096983252, 1193, 14656767411336522109596, 7437066594207860329532, 7437065275343662748756, 14631202709907666731956, 15229123116632377459164, 1081, 10376373349181222822580, 250, 250, 1113, 9798119601789394229588, 250, 250, 1081, 9945693413641621609428, 250, 250, 10350548724300940577612, 10534363145254574492692, 250, 59]
private theorem r53_0 : insertionInterval 7 (reps7[53]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat53_0 (by decide +kernel)
private def dat53_32 : Array Nat := #[1081, 1146, 1193, 1146, 1113, 1146, 1146, 378, 1081, 12721588375553189613700, 1193, 12757799560660338147652, 12720342980172751864004, 490, 12757734117728119718252, 59, 1081, 1146, 250, 250, 1113, 1146, 250, 59, 1081, 1146, 250, 59, 12730239640903913341052, 59, 59, 59]
private theorem r53_32 : insertionInterval 7 (reps7[53]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat53_32 (by decide +kernel)
private def dat53_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_64 : insertionInterval 7 (reps7[53]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat53_64 (by decide +kernel)
private def dat53_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r53_96 : insertionInterval 7 (reps7[53]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat53_96 (by decide +kernel)
private theorem p53 : familyInterval 7 reps7 reps8 53 54 := singleton_family (join_interval (join_interval r53_0 r53_32) (join_interval r53_64 r53_96))
theorem residual_extension_7_53 : familyInterval 7 reps7 reps8 53 54 := p53
#print axioms residual_extension_7_53
end Erdos151.Order67.ResidualAtlas
