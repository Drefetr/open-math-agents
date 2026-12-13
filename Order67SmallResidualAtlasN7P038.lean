import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat38_0 : Array Nat := #[1081, 1329, 1193, 14317706918844802214988, 1113, 14778740501759557901324, 1225, 14927496245734401477020, 1081, 1329, 1193, 14677413601975881238628, 250, 250, 250, 250, 1081, 1329, 14804202155859164398404, 14807550038473596541676, 1113, 14804917675145551680308, 14804919918149272404796, 17453574426274270056868, 1081, 1329, 14788202151710078077620, 15238920293001969307988, 250, 250, 250, 59]
private theorem r38_0 : insertionInterval 7 (reps7[38]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat38_0 (by decide +kernel)
private def dat38_32 : Array Nat := #[1081, 1210, 1193, 14970253834562924843276, 1113, 1242, 1225, 12757121513829555079500, 1081, 1210, 1193, 15248109747308157012100, 250, 250, 250, 59, 1081, 442, 14945940993095412318588, 442, 1113, 442, 12758304104556202099132, 59, 1081, 442, 14971949281493106884804, 59, 250, 59, 59, 59]
private theorem r38_32 : insertionInterval 7 (reps7[38]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat38_32 (by decide +kernel)
private def dat38_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r38_64 : insertionInterval 7 (reps7[38]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat38_64 (by decide +kernel)
private def dat38_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r38_96 : insertionInterval 7 (reps7[38]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat38_96 (by decide +kernel)
private theorem p38 : familyInterval 7 reps7 reps8 38 39 := singleton_family (join_interval (join_interval r38_0 r38_32) (join_interval r38_64 r38_96))
theorem residual_extension_7_38 : familyInterval 7 reps7 reps8 38 39 := p38
#print axioms residual_extension_7_38
end Erdos151.Order67.ResidualAtlas
