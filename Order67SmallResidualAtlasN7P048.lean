import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat48_0 : Array Nat := #[1113, 14943596788125522762348, 1129, 14363219972325367810940, 1113, 14510793916118954150100, 250, 250, 1177, 14658331839911635192596, 1193, 14677312534866922406628, 1177, 14632492438144546245300, 250, 250, 1113, 14805329331749259840276, 1129, 14824884235657288450788, 1113, 14780064138934912289460, 250, 250, 1305, 14789285391113372337100, 14785838025236596524180, 17452531957307628126724, 1305, 15238823448015648883172, 250, 59]
private theorem r48_0 : insertionInterval 7 (reps7[48]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat48_0 (by decide +kernel)
private def dat48_32 : Array Nat := #[1113, 14943848929781271790060, 1129, 14970260431632700408068, 1113, 14970836751647516950668, 250, 250, 1177, 14936823314912069583252, 1193, 15248008680199198179620, 1177, 15248044568258729771204, 250, 59, 1113, 14946010658152157053332, 1129, 15248582889151939576100, 1113, 15248618777211471167684, 250, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r48_32 : insertionInterval 7 (reps7[48]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat48_32 (by decide +kernel)
private def dat48_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r48_64 : insertionInterval 7 (reps7[48]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat48_64 (by decide +kernel)
private def dat48_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r48_96 : insertionInterval 7 (reps7[48]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat48_96 (by decide +kernel)
private theorem p48 : familyInterval 7 reps7 reps8 48 49 := singleton_family (join_interval (join_interval r48_0 r48_32) (join_interval r48_64 r48_96))
theorem residual_extension_7_48 : familyInterval 7 reps7 reps8 48 49 := p48
#print axioms residual_extension_7_48
end Erdos151.Order67.ResidualAtlas
