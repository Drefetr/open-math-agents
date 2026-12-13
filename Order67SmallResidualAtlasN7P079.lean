import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat79_0 : Array Nat := #[1081, 1585, 1321, 9945931832292743908100, 1113, 1681, 1353, 17462261843569226580004, 1081, 1585, 1321, 7741507776655774487564, 1177, 1681, 8019226733239953032076, 17020728804091599260340, 1081, 1585, 1321, 9955659608550868585484, 1113, 10242057010349161843596, 1353, 17176913771142793167540, 1081, 1585, 1321, 9955659608550868585524, 1248, 1248, 1248, 59]
private theorem r79_0 : insertionInterval 7 (reps7[79]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat79_0 (by decide +kernel)
private def dat79_32 : Array Nat := #[1081, 1585, 378, 378, 1113, 1681, 378, 378, 1081, 1585, 378, 378, 1177, 1681, 378, 59, 1081, 1585, 378, 378, 1113, 12879398730201568382092, 378, 59, 1081, 1585, 378, 59, 1248, 59, 59, 59]
private theorem r79_32 : insertionInterval 7 (reps7[79]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat79_32 (by decide +kernel)
private def dat79_64 : Array Nat := #[1081, 1146, 1321, 698, 1113, 698, 1353, 698, 1081, 634, 1321, 634, 1177, 634, 15230818299682032223372, 59, 1081, 1146, 1321, 698, 1113, 1146, 1353, 59, 1081, 634, 1321, 59, 1248, 59, 59, 59]
private theorem r79_64 : insertionInterval 7 (reps7[79]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat79_64 (by decide +kernel)
private def dat79_96 : Array Nat := #[1081, 1146, 378, 378, 1113, 698, 378, 59, 1081, 634, 378, 59, 1177, 59, 59, 59, 1081, 1146, 378, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r79_96 : insertionInterval 7 (reps7[79]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat79_96 (by decide +kernel)
private theorem p79 : familyInterval 7 reps7 reps8 79 80 := singleton_family (join_interval (join_interval r79_0 r79_32) (join_interval r79_64 r79_96))
theorem residual_extension_7_79 : familyInterval 7 reps7 reps8 79 80 := p79
#print axioms residual_extension_7_79
end Erdos151.Order67.ResidualAtlas
