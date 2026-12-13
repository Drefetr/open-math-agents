import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat25_0 : Array Nat := #[1081, 14907387847121321372076, 1193, 3154506451302466429868, 1113, 5654073909582293967788, 14924144272936847147540, 14924254049277133324756, 1081, 7876805098702891491660, 1193, 12304807541874129768628, 1210, 12720444311713989296316, 12719694884038606717164, 12896044588612021485660, 1081, 10376372556983095042380, 1146, 14942698400813949780156, 1113, 14804917675145551679668, 14943067836171119853804, 15248614555086812151900, 1081, 250, 250, 250, 250, 250, 250, 59]
private theorem r25_0 : insertionInterval 7 (reps7[25]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat25_0 (by decide +kernel)
private def dat25_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r25_32 : insertionInterval 7 (reps7[25]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat25_32 (by decide +kernel)
private def dat25_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r25_64 : insertionInterval 7 (reps7[25]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat25_64 (by decide +kernel)
private def dat25_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r25_96 : insertionInterval 7 (reps7[25]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat25_96 (by decide +kernel)
private theorem p25 : familyInterval 7 reps7 reps8 25 26 := singleton_family (join_interval (join_interval r25_0 r25_32) (join_interval r25_64 r25_96))
theorem residual_extension_7_25 : familyInterval 7 reps7 reps8 25 26 := p25
#print axioms residual_extension_7_25
end Erdos151.Order67.ResidualAtlas
