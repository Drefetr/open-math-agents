import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat86_0 : Array Nat := #[1081, 1201, 1129, 1249, 1305, 1681, 1353, 17461147202661310824596, 1081, 1201, 378, 378, 1305, 1681, 378, 378, 1081, 698, 1129, 698, 1305, 698, 1353, 698, 1081, 698, 378, 250, 1305, 698, 378, 59]
private theorem r86_0 : insertionInterval 7 (reps7[86]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat86_0 (by decide +kernel)
private def dat86_32 : Array Nat := #[1081, 1201, 1129, 1249, 1561, 1681, 12895578043838376215732, 17322762713137550461716, 1081, 1201, 378, 378, 1561, 1681, 378, 59, 1081, 442, 1129, 442, 1561, 442, 17306583663383651320932, 59, 1081, 442, 378, 59, 1561, 59, 59, 59]
private theorem r86_32 : insertionInterval 7 (reps7[86]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat86_32 (by decide +kernel)
private def dat86_64 : Array Nat := #[1081, 1201, 1129, 1249, 1305, 15247504004362042084532, 1353, 17461147202661310825236, 1081, 1201, 378, 378, 1305, 17444359903106634878052, 378, 59, 1081, 698, 1129, 698, 1305, 698, 1353, 59, 1081, 698, 378, 59, 1305, 59, 59, 59]
private theorem r86_64 : insertionInterval 7 (reps7[86]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat86_64 (by decide +kernel)
private def dat86_96 : Array Nat := #[1081, 1201, 1129, 1249, 1824, 1824, 1824, 59, 1081, 1201, 378, 59, 1824, 59, 59, 59, 1081, 442, 1129, 59, 1824, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r86_96 : insertionInterval 7 (reps7[86]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat86_96 (by decide +kernel)
private theorem p86 : familyInterval 7 reps7 reps8 86 87 := singleton_family (join_interval (join_interval r86_0 r86_32) (join_interval r86_64 r86_96))
theorem residual_extension_7_86 : familyInterval 7 reps7 reps8 86 87 := p86
#print axioms residual_extension_7_86
end Erdos151.Order67.ResidualAtlas
