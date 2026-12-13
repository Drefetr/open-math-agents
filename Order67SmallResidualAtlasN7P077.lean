import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat77_0 : Array Nat := #[1081, 1762, 1193, 1762, 1113, 14510793916118954150844, 14509092531276235277452, 14927597972550345884636, 1081, 14658331839911635192212, 1193, 14660018711750211371396, 1305, 14657352439483565375988, 1450, 17461653857619272040668, 1081, 14805329331749259839868, 250, 250, 1113, 14778983274476735039932, 250, 250, 1081, 14788204394713799723204, 250, 250, 1305, 15238924779009411678332, 250, 59]
private theorem r77_0 : insertionInterval 7 (reps7[77]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat77_0 (by decide +kernel)
private def dat77_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r77_32 : insertionInterval 7 (reps7[77]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat77_32 (by decide +kernel)
private def dat77_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r77_64 : insertionInterval 7 (reps7[77]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat77_64 (by decide +kernel)
private def dat77_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r77_96 : insertionInterval 7 (reps7[77]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat77_96 (by decide +kernel)
private theorem p77 : familyInterval 7 reps7 reps8 77 78 := singleton_family (join_interval (join_interval r77_0 r77_32) (join_interval r77_64 r77_96))
theorem residual_extension_7_77 : familyInterval 7 reps7 reps8 77 78 := p77
#print axioms residual_extension_7_77
end Erdos151.Order67.ResidualAtlas
