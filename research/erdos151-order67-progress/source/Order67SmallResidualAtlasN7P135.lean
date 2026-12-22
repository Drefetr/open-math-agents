import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat135_0 : Array Nat := #[1081, 1585, 1193, 14656674524044720213068, 1113, 14804788899793967516748, 1353, 15219291899379264913508, 1081, 1585, 1193, 14677312534866922406700, 1417, 14677415976920998249332, 1417, 17444324146988498649460, 1081, 1585, 1353, 14824951789651707364212, 1113, 14824920123716820042540, 1353, 17453581155285448819060, 1081, 1585, 14649649172506934346892, 17443885046022950945316, 14788035641119413404812, 17452534068369953948196, 250, 59]
private theorem r135_0 : insertionInterval 7 (reps7[135]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat135_0 (by decide +kernel)
private def dat135_32 : Array Nat := #[1081, 1585, 1193, 14971408849537696596844, 1113, 14971951392555432706924, 1482, 17462261843569226580316, 1081, 1585, 1193, 17461719300551490470420, 490, 490, 378, 59, 1081, 1585, 474, 474, 1113, 17462261843569226580500, 442, 59, 1081, 1585, 474, 59, 490, 59, 59, 59]
private theorem r135_32 : insertionInterval 7 (reps7[135]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat135_32 (by decide +kernel)
private def dat135_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r135_64 : insertionInterval 7 (reps7[135]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat135_64 (by decide +kernel)
private def dat135_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r135_96 : insertionInterval 7 (reps7[135]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat135_96 (by decide +kernel)
private theorem p135 : familyInterval 7 reps7 reps8 135 136 := singleton_family (join_interval (join_interval r135_0 r135_32) (join_interval r135_64 r135_96))
theorem residual_extension_7_135 : familyInterval 7 reps7 reps8 135 136 := p135
#print axioms residual_extension_7_135
end Erdos151.Order67.ResidualAtlas
