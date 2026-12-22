import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat95_0 : Array Nat := #[1081, 1137, 3295162311947163241620, 3292892919947282588708, 5656343301582174620820, 5654073909582293967908, 4928280126785616284164, 4928170747918364121540, 1081, 378, 7289494893417995635172, 378, 7437066594207860328932, 378, 7391569903075231695052, 378, 1081, 1137, 1338, 1338, 1338, 1338, 1338, 442, 1081, 378, 1338, 378, 1338, 378, 1338, 59]
private theorem r95_0 : insertionInterval 7 (reps7[95]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat95_0 (by decide +kernel)
private def dat95_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r95_32 : insertionInterval 7 (reps7[95]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat95_32 (by decide +kernel)
private def dat95_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r95_64 : insertionInterval 7 (reps7[95]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat95_64 (by decide +kernel)
private def dat95_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r95_96 : insertionInterval 7 (reps7[95]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat95_96 (by decide +kernel)
private theorem p95 : familyInterval 7 reps7 reps8 95 96 := singleton_family (join_interval (join_interval r95_0 r95_32) (join_interval r95_64 r95_96))
theorem residual_extension_7_95 : familyInterval 7 reps7 reps8 95 96 := p95
#print axioms residual_extension_7_95
end Erdos151.Order67.ResidualAtlas
