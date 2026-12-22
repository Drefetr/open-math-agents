import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat69_0 : Array Nat := #[569, 625, 46844476311053962476, 48459603985511357292, 47420796325870505196, 48495632232776473452, 47315292721844454620, 49724386057775548860, 569, 250, 47993471528373683340, 250, 47995714532095329420, 250, 48071712844391940876, 250, 569, 625, 826, 48641155414209172124, 826, 48643406664268518044, 826, 58371322113559167452, 569, 250, 826, 250, 826, 250, 826, 51]
private theorem r69_0 : insertionInterval 6 (reps6[69]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat69_0 (by decide +kernel)
private def dat69_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r69_32 : insertionInterval 6 (reps6[69]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat69_32 (by decide +kernel)
private theorem p69 : familyInterval 6 reps6 reps7 69 70 := singleton_family (join_interval r69_0 r69_32)
private def dat70_0 : Array Nat := #[634, 754, 874, 46702804272031113924, 858, 47279264474581181124, 858, 49585072436859642036, 698, 698, 938, 938, 922, 922, 922, 922, 634, 634, 874, 874, 858, 858, 858, 858, 634, 712, 874, 712, 858, 712, 858, 51]
private theorem r70_0 : insertionInterval 6 (reps6[70]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat70_0 (by decide +kernel)
private def dat70_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r70_32 : insertionInterval 6 (reps6[70]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat70_32 (by decide +kernel)
private theorem p70 : familyInterval 6 reps6 reps7 70 71 := singleton_family (join_interval r70_0 r70_32)
private def dat71_0 : Array Nat := #[569, 625, 48533375683843425524, 48533886991109033076, 48535486746169246964, 48536138241168378996, 48535486746169246972, 48645921797133337340, 569, 250, 30699648957131883500, 250, 30701891960853529580, 250, 30710336244514063460, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_0 : insertionInterval 6 (reps6[71]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat71_0 (by decide +kernel)
private def dat71_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r71_32 : insertionInterval 6 (reps6[71]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat71_32 (by decide +kernel)
private theorem p71 : familyInterval 6 reps6 reps7 71 72 := singleton_family (join_interval r71_0 r71_32)
theorem residual_extension_6_69 : familyInterval 6 reps6 reps7 69 72 := (join_family p69 (join_family p70 p71))
#print axioms residual_extension_6_69
end Erdos151.Order67.ResidualAtlas
