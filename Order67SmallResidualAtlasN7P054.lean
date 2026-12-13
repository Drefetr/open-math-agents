import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat54_0 : Array Nat := #[1081, 1809, 1129, 14317637253787924769180, 1225, 1809, 1225, 14474369250930824747716, 1081, 1809, 1258, 14660018711750211371708, 1809, 1809, 14492852129354837230508, 17442738739180029903316, 1081, 1809, 1129, 14807590148657786227364, 1809, 1809, 14778768076961435190236, 17451959859417448481244, 1081, 1809, 250, 250, 1809, 1809, 250, 59]
private theorem r54_0 : insertionInterval 7 (reps7[54]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat54_0 (by decide +kernel)
private def dat54_32 : Array Nat := #[1081, 1258, 1129, 1258, 1225, 1258, 1225, 1258, 1081, 1258, 1258, 1258, 1258, 490, 1258, 59, 1081, 10239688397320645777740, 1129, 1258, 12729530323412839334180, 10242057010349161843268, 14971913393433560547548, 59, 1081, 9937282941855050764524, 250, 59, 12453538479764044546324, 59, 59, 59]
private theorem r54_32 : insertionInterval 7 (reps7[54]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat54_32 (by decide +kernel)
private def dat54_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r54_64 : insertionInterval 7 (reps7[54]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat54_64 (by decide +kernel)
private def dat54_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r54_96 : insertionInterval 7 (reps7[54]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat54_96 (by decide +kernel)
private theorem p54 : familyInterval 7 reps7 reps8 54 55 := singleton_family (join_interval (join_interval r54_0 r54_32) (join_interval r54_64 r54_96))
theorem residual_extension_7_54 : familyInterval 7 reps7 reps8 54 55 := p54
#print axioms residual_extension_7_54
end Erdos151.Order67.ResidualAtlas
