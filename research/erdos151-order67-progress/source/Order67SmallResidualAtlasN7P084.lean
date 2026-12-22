import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat84_0 : Array Nat := #[1081, 1697, 1697, 1697, 1113, 14943023371371145075428, 14943059391372071109348, 14970832133698663549612, 1081, 1697, 1697, 1697, 1305, 14658496503322765693916, 14658498746326486418396, 17297427722195659983204, 1081, 1146, 1146, 250, 1113, 1370, 1370, 250, 1081, 1338, 1338, 250, 1305, 1338, 1338, 59]
private theorem r84_0 : insertionInterval 7 (reps7[84]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat84_0 (by decide +kernel)
private def dat84_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r84_32 : insertionInterval 7 (reps7[84]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat84_32 (by decide +kernel)
private def dat84_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r84_64 : insertionInterval 7 (reps7[84]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat84_64 (by decide +kernel)
private def dat84_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r84_96 : insertionInterval 7 (reps7[84]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat84_96 (by decide +kernel)
private theorem p84 : familyInterval 7 reps7 reps8 84 85 := singleton_family (join_interval (join_interval r84_0 r84_32) (join_interval r84_64 r84_96))
theorem residual_extension_7_84 : familyInterval 7 reps7 reps8 84 85 := p84
#print axioms residual_extension_7_84
end Erdos151.Order67.ResidualAtlas
