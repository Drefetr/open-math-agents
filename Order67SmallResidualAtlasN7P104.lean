import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat104_0 : Array Nat := #[1081, 1585, 1321, 3286475818791729860756, 1177, 5656269942716100087956, 1225, 14475695131110151456828, 1081, 1585, 1321, 17443885046022950945084, 1177, 17444427589042574491964, 1482, 17462261843569226580076, 1081, 1585, 1321, 10395503930109485253708, 1353, 10536052127060519847084, 1353, 17174578936206667154292, 1081, 1585, 1321, 17175695688176790766444, 490, 490, 250, 59]
private theorem r104_0 : insertionInterval 7 (reps7[104]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat104_0 (by decide +kernel)
private def dat104_32 : Array Nat := #[1081, 1585, 1225, 12896623019689547236524, 1177, 12757227462770158502988, 1225, 17322691068959867896692, 1081, 1585, 474, 474, 1177, 17323303277034238149484, 378, 59, 1081, 1585, 10238778661949563077732, 17168197194769284826180, 12452964270811539080292, 17306583663383651320900, 442, 59, 1081, 1585, 474, 59, 490, 59, 59, 59]
private theorem r104_32 : insertionInterval 7 (reps7[104]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat104_32 (by decide +kernel)
private def dat104_64 : Array Nat := #[1081, 1482, 1321, 1482, 1177, 1482, 1225, 1482, 1081, 15230818299682032223068, 1321, 730, 1177, 874, 1482, 59, 1081, 1482, 1321, 1482, 1353, 698, 1353, 59, 1081, 15238922667947085857852, 1321, 59, 490, 59, 59, 59]
private theorem r104_64 : insertionInterval 7 (reps7[104]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat104_64 (by decide +kernel)
private def dat104_96 : Array Nat := #[1081, 1482, 1225, 826, 1177, 1482, 1225, 59, 1081, 15248112122253274022972, 474, 59, 1177, 59, 59, 59, 1081, 1920, 1920, 59, 1920, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r104_96 : insertionInterval 7 (reps7[104]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat104_96 (by decide +kernel)
private theorem p104 : familyInterval 7 reps7 reps8 104 105 := singleton_family (join_interval (join_interval r104_0 r104_32) (join_interval r104_64 r104_96))
theorem residual_extension_7_104 : familyInterval 7 reps7 reps8 104 105 := p104
#print axioms residual_extension_7_104
end Erdos151.Order67.ResidualAtlas
