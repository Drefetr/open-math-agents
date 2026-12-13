import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat148_0 : Array Nat := #[1305, 1233, 1577, 1249, 1305, 1233, 1490, 1490, 1305, 1490, 1577, 1762, 1305, 1490, 8017491438359532864452, 1490, 1305, 1490, 1577, 1762, 1305, 1490, 10378098219042429535172, 1490, 1305, 474, 1577, 474, 1305, 474, 9955661983495985594956, 59]
private theorem r148_0 : insertionInterval 7 (reps7[148]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat148_0 (by decide +kernel)
private def dat148_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r148_32 : insertionInterval 7 (reps7[148]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat148_32 (by decide +kernel)
private def dat148_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r148_64 : insertionInterval 7 (reps7[148]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat148_64 (by decide +kernel)
private def dat148_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r148_96 : insertionInterval 7 (reps7[148]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat148_96 (by decide +kernel)
private theorem p148 : familyInterval 7 reps7 reps8 148 149 := singleton_family (join_interval (join_interval r148_0 r148_32) (join_interval r148_64 r148_96))
theorem residual_extension_7_148 : familyInterval 7 reps7 reps8 148 149 := p148
#print axioms residual_extension_7_148
end Erdos151.Order67.ResidualAtlas
