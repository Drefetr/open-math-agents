import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat107_0 : Array Nat := #[1177, 1361, 1193, 1633, 1177, 1361, 1434, 17176875772020921008180, 1177, 1434, 1193, 1706, 1177, 1434, 1434, 1434, 1305, 1361, 1577, 1633, 1305, 1361, 9752759337509918507316, 17176875772020921008860, 1305, 474, 1577, 474, 1305, 474, 1434, 59]
private theorem r107_0 : insertionInterval 7 (reps7[107]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat107_0 (by decide +kernel)
private def dat107_32 : Array Nat := #[1177, 1633, 1193, 1633, 1177, 12713992773856251088044, 442, 442, 1177, 1706, 1193, 1706, 1177, 1434, 442, 59, 1577, 1633, 1577, 1633, 1706, 17168232950887421054044, 442, 59, 1577, 474, 1577, 59, 1706, 59, 59, 59]
private theorem r107_32 : insertionInterval 7 (reps7[107]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat107_32 (by decide +kernel)
private def dat107_64 : Array Nat := #[1177, 1361, 1193, 14918378699492845325484, 1177, 1361, 698, 698, 1177, 1434, 1193, 858, 1177, 1434, 698, 59, 1305, 1361, 1434, 17176843842203257244764, 1305, 1361, 698, 59, 1305, 474, 1434, 59, 1305, 59, 59, 59]
private theorem r107_64 : insertionInterval 7 (reps7[107]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat107_64 (by decide +kernel)
private def dat107_96 : Array Nat := #[1177, 14971947038489386161308, 1193, 12895001459940768484420, 1177, 15247537781359373192260, 442, 59, 1177, 1434, 1193, 59, 1177, 59, 59, 59, 1920, 1920, 1920, 59, 1920, 59, 59, 59, 1920, 59, 59, 59, 59, 59, 59, 59]
private theorem r107_96 : insertionInterval 7 (reps7[107]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat107_96 (by decide +kernel)
private theorem p107 : familyInterval 7 reps7 reps8 107 108 := singleton_family (join_interval (join_interval r107_0 r107_32) (join_interval r107_64 r107_96))
theorem residual_extension_7_107 : familyInterval 7 reps7 reps8 107 108 := p107
#print axioms residual_extension_7_107
end Erdos151.Order67.ResidualAtlas
