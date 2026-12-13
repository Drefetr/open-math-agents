import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat125_0 : Array Nat := #[1081, 1617, 1193, 14943643892303167327180, 1113, 1617, 14943059391372071109780, 14945976881154943910948, 1081, 14658496371381369868828, 1193, 14658498482443695229412, 250, 250, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r125_0 : insertionInterval 7 (reps7[125]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat125_0 (by decide +kernel)
private def dat125_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r125_32 : insertionInterval 7 (reps7[125]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat125_32 (by decide +kernel)
private def dat125_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r125_64 : insertionInterval 7 (reps7[125]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat125_64 (by decide +kernel)
private def dat125_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r125_96 : insertionInterval 7 (reps7[125]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat125_96 (by decide +kernel)
private theorem p125 : familyInterval 7 reps7 reps8 125 126 := singleton_family (join_interval (join_interval r125_0 r125_32) (join_interval r125_64 r125_96))
theorem residual_extension_7_125 : familyInterval 7 reps7 reps8 125 126 := p125
#print axioms residual_extension_7_125
end Erdos151.Order67.ResidualAtlas
