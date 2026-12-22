import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat59_0 : Array Nat := #[1129, 1137, 1129, 250, 5656343301582174620804, 12158717937678904466252, 14510713827142222840652, 250, 8017490514220009720964, 12306289638468798651212, 14658285527932117025612, 250, 7437066594207860329044, 12270688683379942495252, 14631297707162819167252, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_0 : insertionInterval 7 (reps7[59]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat59_0 (by decide +kernel)
private def dat59_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_32 : insertionInterval 7 (reps7[59]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat59_32 (by decide +kernel)
private def dat59_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_64 : insertionInterval 7 (reps7[59]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat59_64 (by decide +kernel)
private def dat59_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_96 : insertionInterval 7 (reps7[59]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat59_96 (by decide +kernel)
private theorem p59 : familyInterval 7 reps7 reps8 59 60 := singleton_family (join_interval (join_interval r59_0 r59_32) (join_interval r59_64 r59_96))
theorem residual_extension_7_59 : familyInterval 7 reps7 reps8 59 60 := p59
#print axioms residual_extension_7_59
end Erdos151.Order67.ResidualAtlas
