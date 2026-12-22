import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat158_0 : Array Nat := #[1081, 1201, 1129, 1249, 1305, 14935033001019417562300, 14943680044245490107580, 14971951392555432706948, 1081, 1201, 378, 378, 1305, 8019294155293101919380, 378, 378, 1081, 442, 1129, 442, 1305, 442, 10380441499872804242580, 442, 1081, 442, 378, 250, 1305, 442, 378, 59]
private theorem r158_0 : insertionInterval 7 (reps7[158]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat158_0 (by decide +kernel)
private def dat158_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r158_32 : insertionInterval 7 (reps7[158]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat158_32 (by decide +kernel)
private def dat158_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r158_64 : insertionInterval 7 (reps7[158]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat158_64 (by decide +kernel)
private def dat158_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r158_96 : insertionInterval 7 (reps7[158]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat158_96 (by decide +kernel)
private theorem p158 : familyInterval 7 reps7 reps8 158 159 := singleton_family (join_interval (join_interval r158_0 r158_32) (join_interval r158_64 r158_96))
theorem residual_extension_7_158 : familyInterval 7 reps7 reps8 158 159 := p158
#print axioms residual_extension_7_158
end Erdos151.Order67.ResidualAtlas
