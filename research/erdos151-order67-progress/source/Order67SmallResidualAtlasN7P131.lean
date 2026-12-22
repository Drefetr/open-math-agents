import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat131_0 : Array Nat := #[1081, 1201, 1321, 14942691803744174216348, 1113, 1233, 1609, 12713988287848793049812, 1081, 1201, 1321, 14936820939966952573652, 1338, 1458, 14946010658152157053956, 17462261843569226580100, 1081, 442, 1321, 442, 1113, 442, 1609, 442, 1081, 442, 1321, 442, 1338, 250, 10536085904057732990076, 59]
private theorem r131_0 : insertionInterval 7 (reps7[131]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat131_0 (by decide +kernel)
private def dat131_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_32 : insertionInterval 7 (reps7[131]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat131_32 (by decide +kernel)
private def dat131_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r131_64 : insertionInterval 7 (reps7[131]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat131_64 (by decide +kernel)
private def dat131_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_96 : insertionInterval 7 (reps7[131]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat131_96 (by decide +kernel)
private theorem p131 : familyInterval 7 reps7 reps8 131 132 := singleton_family (join_interval (join_interval r131_0 r131_32) (join_interval r131_64 r131_96))
theorem residual_extension_7_131 : familyInterval 7 reps7 reps8 131 132 := p131
#print axioms residual_extension_7_131
end Erdos151.Order67.ResidualAtlas
