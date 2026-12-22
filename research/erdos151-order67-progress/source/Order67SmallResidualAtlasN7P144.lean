import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat144_0 : Array Nat := #[1081, 1585, 1193, 1762, 1113, 14943139480348802419812, 1225, 14971917615558219563812, 1081, 1585, 1193, 12308159909396777864252, 1305, 1842, 1450, 17461721411613816291524, 1081, 1585, 250, 250, 1113, 10380407590934195735692, 250, 250, 1081, 1585, 250, 250, 1305, 1842, 250, 59]
private theorem r144_0 : insertionInterval 7 (reps7[144]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat144_0 (by decide +kernel)
private def dat144_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r144_32 : insertionInterval 7 (reps7[144]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat144_32 (by decide +kernel)
private def dat144_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r144_64 : insertionInterval 7 (reps7[144]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat144_64 (by decide +kernel)
private def dat144_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r144_96 : insertionInterval 7 (reps7[144]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat144_96 (by decide +kernel)
private theorem p144 : familyInterval 7 reps7 reps8 144 145 := singleton_family (join_interval (join_interval r144_0 r144_32) (join_interval r144_64 r144_96))
theorem residual_extension_7_144 : familyInterval 7 reps7 reps8 144 145 := p144
#print axioms residual_extension_7_144
end Erdos151.Order67.ResidualAtlas
