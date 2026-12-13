import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat136_0 : Array Nat := #[1113, 14943596788125522762932, 1129, 14353492197126095178340, 1113, 14510253484163543861860, 1417, 15219260233446272401516, 1177, 14658319304929322796188, 1321, 14675117030044418573012, 1177, 14675727127058453660372, 1417, 15228988008641408893276, 1113, 10378059956037781394196, 1129, 10343622197969630169884, 1113, 490, 250, 250, 1321, 14789283280051046515780, 1321, 15238787559956117291556, 490, 490, 250, 59]
private theorem r136_0 : insertionInterval 7 (reps7[136]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat136_0 (by decide +kernel)
private def dat136_32 : Array Nat := #[1113, 12730055845440703173396, 1129, 474, 1113, 12713992773856251087644, 378, 378, 1177, 14936823314912069583940, 474, 474, 1177, 15248044568258729771556, 378, 59, 1113, 14946010658152157053980, 1129, 474, 1113, 490, 250, 59, 14943848929781271790724, 17462261843569226580564, 474, 59, 490, 59, 59, 59]
private theorem r136_32 : insertionInterval 7 (reps7[136]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat136_32 (by decide +kernel)
private def dat136_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r136_64 : insertionInterval 7 (reps7[136]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat136_64 (by decide +kernel)
private def dat136_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r136_96 : insertionInterval 7 (reps7[136]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat136_96 (by decide +kernel)
private theorem p136 : familyInterval 7 reps7 reps8 136 137 := singleton_family (join_interval (join_interval r136_0 r136_32) (join_interval r136_64 r136_96))
theorem residual_extension_7_136 : familyInterval 7 reps7 reps8 136 137 := p136
#print axioms residual_extension_7_136
end Erdos151.Order67.ResidualAtlas
