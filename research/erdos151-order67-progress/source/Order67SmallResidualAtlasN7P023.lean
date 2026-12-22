import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat23_0 : Array Nat := #[1081, 1361, 1193, 14317706918844802214900, 1113, 1361, 14509092531276235277100, 14503187495771178048196, 1081, 14646900436866056594220, 1193, 14660018447867420183236, 7437066594207860329524, 14492235566660797340716, 14631196376171069146156, 17442738739180029903308, 1081, 1361, 1146, 14823292362720439963820, 1113, 1361, 14778979184293471387980, 14823292362720439963828, 1081, 14787963733058955778420, 250, 250, 14777767302025458485692, 14823231141910874687716, 250, 59]
private theorem r23_0 : insertionInterval 7 (reps7[23]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat23_0 (by decide +kernel)
private def dat23_32 : Array Nat := #[1081, 1146, 1193, 14971408849537696596140, 1113, 378, 14925774013601883455860, 378, 1081, 14935197664430548062540, 1193, 14971408849537696596148, 14933952269050110312892, 378, 14971343406605478166756, 59, 1081, 1146, 1146, 1146, 1113, 378, 1146, 59, 1081, 1146, 250, 59, 14946010658152157053052, 59, 59, 59]
private theorem r23_32 : insertionInterval 7 (reps7[23]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat23_32 (by decide +kernel)
private def dat23_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r23_64 : insertionInterval 7 (reps7[23]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat23_64 (by decide +kernel)
private def dat23_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r23_96 : insertionInterval 7 (reps7[23]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat23_96 (by decide +kernel)
private theorem p23 : familyInterval 7 reps7 reps8 23 24 := singleton_family (join_interval (join_interval r23_0 r23_32) (join_interval r23_64 r23_96))
theorem residual_extension_7_23 : familyInterval 7 reps7 reps8 23 24 := p23
#print axioms residual_extension_7_23
end Erdos151.Order67.ResidualAtlas
