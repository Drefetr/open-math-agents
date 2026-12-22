import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat124_0 : Array Nat := #[1081, 1617, 1193, 14916757666960161538836, 1113, 1617, 1225, 14970731198531107914524, 1081, 14935197532489152238404, 1193, 14971307518545946575540, 250, 250, 250, 250, 1081, 1617, 1321, 14945940993095412319164, 1113, 1617, 14943270498704107308172, 17462223844447354421540, 1081, 12455700076193534446644, 1321, 15248650443146358489532, 250, 250, 250, 59]
private theorem r124_0 : insertionInterval 7 (reps7[124]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat124_0 (by decide +kernel)
private def dat124_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r124_32 : insertionInterval 7 (reps7[124]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat124_32 (by decide +kernel)
private def dat124_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r124_64 : insertionInterval 7 (reps7[124]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat124_64 (by decide +kernel)
private def dat124_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r124_96 : insertionInterval 7 (reps7[124]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat124_96 (by decide +kernel)
private theorem p124 : familyInterval 7 reps7 reps8 124 125 := singleton_family (join_interval (join_interval r124_0 r124_32) (join_interval r124_64 r124_96))
theorem residual_extension_7_124 : familyInterval 7 reps7 reps8 124 125 := p124
#print axioms residual_extension_7_124
end Erdos151.Order67.ResidualAtlas
