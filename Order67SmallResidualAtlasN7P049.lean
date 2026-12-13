import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat49_0 : Array Nat := #[1113, 14907387847121321372276, 1129, 12700735168862513963308, 1113, 14923567820980636623148, 250, 250, 1177, 8015259121342001226780, 1193, 12719859283566946029908, 1177, 14934045024400516845908, 250, 250, 1113, 10376406333980308186140, 1129, 12729082514866815766868, 1113, 14943268255700386582868, 250, 250, 14943667377321782346268, 14943844575715225244172, 12730034867308600066532, 12896690309801174960332, 14943680044245490106852, 15248652422267288946892, 250, 59]
private theorem r49_0 : insertionInterval 7 (reps7[49]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat49_0 (by decide +kernel)
private def dat49_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_32 : insertionInterval 7 (reps7[49]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat49_32 (by decide +kernel)
private def dat49_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r49_64 : insertionInterval 7 (reps7[49]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat49_64 (by decide +kernel)
private def dat49_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r49_96 : insertionInterval 7 (reps7[49]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat49_96 (by decide +kernel)
private theorem p49 : familyInterval 7 reps7 reps8 49 50 := singleton_family (join_interval (join_interval r49_0 r49_32) (join_interval r49_64 r49_96))
theorem residual_extension_7_49 : familyInterval 7 reps7 reps8 49 50 := p49
#print axioms residual_extension_7_49
end Erdos151.Order67.ResidualAtlas
