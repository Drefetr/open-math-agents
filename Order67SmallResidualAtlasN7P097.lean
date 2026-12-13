import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat97_0 : Array Nat := #[1081, 1329, 1225, 3294047671039247485676, 1225, 5654654451721768143596, 1225, 4928424604262756712868, 1081, 1329, 1673, 7981360607758606042196, 1673, 7990583839057974428756, 1673, 16836232644104052442132, 1081, 1329, 1146, 1394, 1146, 1394, 250, 250, 1081, 1329, 1594, 17452396849316659561028, 1594, 17452432737376191152708, 250, 59]
private theorem r97_0 : insertionInterval 7 (reps7[97]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat97_0 (by decide +kernel)
private def dat97_32 : Array Nat := #[1081, 378, 1225, 378, 1225, 378, 1225, 378, 1081, 378, 1673, 378, 1673, 378, 1673, 59, 1081, 378, 1146, 378, 1146, 378, 250, 59, 1081, 378, 1594, 59, 1594, 59, 59, 59]
private theorem r97_32 : insertionInterval 7 (reps7[97]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat97_32 (by decide +kernel)
private def dat97_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r97_64 : insertionInterval 7 (reps7[97]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat97_64 (by decide +kernel)
private def dat97_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r97_96 : insertionInterval 7 (reps7[97]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat97_96 (by decide +kernel)
private theorem p97 : familyInterval 7 reps7 reps8 97 98 := singleton_family (join_interval (join_interval r97_0 r97_32) (join_interval r97_64 r97_96))
theorem residual_extension_7_97 : familyInterval 7 reps7 reps8 97 98 := p97
#print axioms residual_extension_7_97
end Erdos151.Order67.ResidualAtlas
