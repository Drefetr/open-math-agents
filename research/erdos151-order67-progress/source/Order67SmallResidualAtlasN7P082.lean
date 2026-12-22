import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat82_0 : Array Nat := #[1081, 1329, 1225, 14942548250406556930972, 1113, 14943023371371145075412, 1225, 14970832529522857935516, 1081, 1329, 14934997244901281334324, 8017670615873905298476, 378, 378, 378, 378, 1081, 1329, 1338, 10378275285494476607884, 1113, 14807626168658713643356, 1338, 15248618777211471167812, 1081, 1329, 1338, 9947010585688595796204, 378, 378, 250, 59]
private theorem r82_0 : insertionInterval 7 (reps7[82]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat82_0 (by decide +kernel)
private def dat82_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r82_32 : insertionInterval 7 (reps7[82]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat82_32 (by decide +kernel)
private def dat82_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r82_64 : insertionInterval 7 (reps7[82]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat82_64 (by decide +kernel)
private def dat82_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r82_96 : insertionInterval 7 (reps7[82]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat82_96 (by decide +kernel)
private theorem p82 : familyInterval 7 reps7 reps8 82 83 := singleton_family (join_interval (join_interval r82_0 r82_32) (join_interval r82_64 r82_96))
theorem residual_extension_7_82 : familyInterval 7 reps7 reps8 82 83 := p82
#print axioms residual_extension_7_82
end Erdos151.Order67.ResidualAtlas
