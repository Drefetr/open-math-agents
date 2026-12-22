import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat55_0 : Array Nat := #[1129, 1137, 1129, 250, 1417, 5610809798284717632316, 1417, 250, 1417, 7971957010922552732476, 1417, 250, 1417, 7434234341312735224228, 1417, 250, 1129, 1137, 1129, 250, 1650, 1650, 14776606349138149901268, 250, 1650, 1650, 14785827469375214584788, 250, 1650, 1650, 14632450348835274294292, 59]
private theorem r55_0 : insertionInterval 7 (reps7[55]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat55_0 (by decide +kernel)
private def dat55_32 : Array Nat := #[1129, 1137, 1129, 250, 1258, 1266, 1258, 250, 1258, 1266, 1258, 250, 490, 490, 490, 59, 1129, 1137, 1129, 250, 1650, 1650, 1650, 59, 1650, 1650, 1650, 59, 490, 59, 59, 59]
private theorem r55_32 : insertionInterval 7 (reps7[55]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat55_32 (by decide +kernel)
private def dat55_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r55_64 : insertionInterval 7 (reps7[55]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat55_64 (by decide +kernel)
private def dat55_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r55_96 : insertionInterval 7 (reps7[55]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat55_96 (by decide +kernel)
private theorem p55 : familyInterval 7 reps7 reps8 55 56 := singleton_family (join_interval (join_interval r55_0 r55_32) (join_interval r55_64 r55_96))
theorem residual_extension_7_55 : familyInterval 7 reps7 reps8 55 56 := p55
#print axioms residual_extension_7_55
end Erdos151.Order67.ResidualAtlas
