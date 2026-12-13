import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat69_0 : Array Nat := #[1081, 14907387847121321372676, 1450, 3292857031887500321732, 1113, 5515723328997260075404, 1738, 4919523440227792918716, 1081, 8015257010279675404684, 1450, 7289351341179604768956, 1338, 14934053600591347745548, 1450, 17461647524432161865980, 1081, 10376406333980308185220, 1146, 442, 1113, 12452957805683159339332, 1146, 442, 1081, 14805493995160390340932, 1146, 442, 1248, 1248, 1248, 59]
private theorem r69_0 : insertionInterval 7 (reps7[69]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat69_0 (by decide +kernel)
private def dat69_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r69_32 : insertionInterval 7 (reps7[69]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat69_32 (by decide +kernel)
private def dat69_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r69_64 : insertionInterval 7 (reps7[69]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat69_64 (by decide +kernel)
private def dat69_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r69_96 : insertionInterval 7 (reps7[69]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat69_96 (by decide +kernel)
private theorem p69 : familyInterval 7 reps7 reps8 69 70 := singleton_family (join_interval (join_interval r69_0 r69_32) (join_interval r69_64 r69_96))
theorem residual_extension_7_69 : familyInterval 7 reps7 reps8 69 70 := p69
#print axioms residual_extension_7_69
end Erdos151.Order67.ResidualAtlas
