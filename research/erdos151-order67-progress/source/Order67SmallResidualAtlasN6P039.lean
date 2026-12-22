import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat39_0 : Array Nat := #[698, 46229629408407792372, 874, 12113015049519047308, 858, 21336378290283258508, 858, 19212410479543751540, 698, 30557102703027757308, 698, 30589329457555839292, 698, 30625357704820955452, 624, 624, 858, 858, 874, 874, 858, 858, 858, 858, 698, 858, 698, 874, 698, 858, 624, 51]
private theorem r39_0 : insertionInterval 6 (reps6[39]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat39_0 (by decide +kernel)
private def dat39_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r39_32 : insertionInterval 6 (reps6[39]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat39_32 (by decide +kernel)
private theorem p39 : familyInterval 6 reps6 reps7 39 40 := singleton_family (join_interval r39_0 r39_32)
private def dat40_0 : Array Nat := #[569, 48429752176115491852, 681, 48472682710692397948, 601, 48508298641088189380, 47417019572131824700, 49724410796795560372, 569, 48003878440289734964, 681, 49692876803200843964, 698, 49726785741927776548, 49692876803200843972, 58373697058691383500, 569, 48645913550796098116, 48465821689424511972, 48641567731078496940, 601, 48643802488462903940, 48508438828820792268, 58371322113559167428, 569, 48645913550796098132, 48544458829770326636, 49726653800531951948, 250, 250, 250, 51]
private theorem r40_0 : insertionInterval 6 (reps6[40]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat40_0 (by decide +kernel)
private def dat40_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r40_32 : insertionInterval 6 (reps6[40]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat40_32 (by decide +kernel)
private theorem p40 : familyInterval 6 reps6 reps7 40 41 := singleton_family (join_interval r40_0 r40_32)
private def dat41_0 : Array Nat := #[569, 48429752176115491868, 48465772177041525788, 48459175107265961124, 601, 39848720946211854996, 39850972196269818516, 39861502803236162108, 569, 48531652233726007956, 48533903483783971476, 48544442337095387708, 698, 48645913550796098092, 48645921797133337132, 58373697058691383508, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_0 : insertionInterval 6 (reps6[41]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat41_0 (by decide +kernel)
private def dat41_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r41_32 : insertionInterval 6 (reps6[41]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat41_32 (by decide +kernel)
private theorem p41 : familyInterval 6 reps6 reps7 41 42 := singleton_family (join_interval r41_0 r41_32)
theorem residual_extension_6_39 : familyInterval 6 reps6 reps7 39 42 := (join_family p39 (join_family p40 p41))
#print axioms residual_extension_6_39
end Erdos151.Order67.ResidualAtlas
