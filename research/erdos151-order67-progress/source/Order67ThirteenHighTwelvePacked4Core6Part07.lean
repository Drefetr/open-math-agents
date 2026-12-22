import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part7_rows_0 : List (Nat × Nat) := [(9078724166689,1057), (9078726263841,65), (9079803151393,65), (9078724133920,65), (9078726329377,1073), (9079803216929,65), (9078726231072,65), (9079836869665,81), (9079803118624,65), (9078723085312,65), (9078724167713,1057), (9078726264865,1057)]

private theorem packed_4_6_part7_check_0 :
    packed_4_6_part7_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_1 : List (Nat × Nat) := [(9079803152417,1057), (9078724166688,1057), (9078726330401,1073), (9079803217953,65), (9078726263840,65), (9079836870689,81), (9079803151392,65), (9078724133888,65), (9078726332449,1073), (9079803220001,1073), (9078726329376,1073), (9079836872737,81)]

private theorem packed_4_6_part7_check_1 :
    packed_4_6_part7_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_2 : List (Nat × Nat) := [(9079803216928,65), (9078726231040,65), (9079837924385,81), (9079836869664,97), (9079803118592,65), (9078723084288,65), (9078724167745,84), (9078726264897,66), (9079803152449,66), (9078724167712,66), (9078726330433,1074), (9079803217985,66)]

private theorem packed_4_6_part7_check_2 :
    packed_4_6_part7_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_3 : List (Nat × Nat) := [(9078726264864,66), (9079836870721,82), (9079803152416,66), (9078724166656,66), (9078726332481,67), (9079803220033,67), (9078726330400,67), (9079836872769,5), (9079803217952,4), (9078726263808,4), (9079837924417,5), (9079836870688,6)]

private theorem packed_4_6_part7_check_3 :
    packed_4_6_part7_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_4 : List (Nat × Nat) := [(9079803151360,4), (9078724132864,4), (9078726332545,84), (9079803220097,67), (9078726332448,67), (9079836872833,83), (9079803220000,67), (9078726329344,67), (9079837924481,5), (9079836872736,6), (9079803216896,4), (9078726230016,4)]

private theorem packed_4_6_part7_check_4 :
    packed_4_6_part7_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_5 : List (Nat × Nat) := [(9079837957345,5), (9079837924384,6), (9079836869632,7), (9079803117568,4), (9078724167746,84), (9078726264898,148), (9079803152450,84), (9078724167744,100), (9078726330434,1074), (9079803217986,66), (9078726264896,66), (9079836870722,82)]

private theorem packed_4_6_part7_check_5 :
    packed_4_6_part7_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_6 : List (Nat × Nat) := [(9079803152448,66), (9078724167680,66), (9078726332482,1074), (9079803220034,1074), (9078726330432,1074), (9079836872770,82), (9079803217984,66), (9078726264832,66), (9079837924418,82), (9079836870720,98), (9079803152384,66), (9078724165632,66)]

private theorem packed_4_6_part7_check_6 :
    packed_4_6_part7_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_7 : List (Nat × Nat) := [(9078726332546,84), (9079803220098,67), (9078726332480,67), (9079836872834,83), (9079803220032,67), (9078726330368,67), (9079837924482,5), (9079836872768,6), (9079803217920,4), (9078726262784,4), (9079837957346,5), (9079837924416,6)]

private theorem packed_4_6_part7_check_7 :
    packed_4_6_part7_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_8 : List (Nat × Nat) := [(9079836870656,7), (9079803150336,4), (9078726332548,84), (9079803220100,84), (9078726332544,100), (9079836872836,83), (9079803220096,67), (9078726332416,67), (9079837924484,83), (9079836872832,99), (9079803219968,67), (9078726328320,67)]

private theorem packed_4_6_part7_check_8 :
    packed_4_6_part7_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part7_rows_9 : List (Nat × Nat) := [(9079837957348,5), (9079837924480,6), (9079836872704,7), (9079803215872,4), (9079837958375,5), (9079837957344,6), (9079837924352,7), (9079836868608,8)]

private theorem packed_4_6_part7_check_9 :
    packed_4_6_part7_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part7_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part7_rows_0,
  packed_4_6_part7_rows_1,
  packed_4_6_part7_rows_2,
  packed_4_6_part7_rows_3,
  packed_4_6_part7_rows_4,
  packed_4_6_part7_rows_5,
  packed_4_6_part7_rows_6,
  packed_4_6_part7_rows_7,
  packed_4_6_part7_rows_8,
  packed_4_6_part7_rows_9]

theorem packed_4_6_part7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part7_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part7_check_0
    · exact packed_4_6_part7_check_1
    · exact packed_4_6_part7_check_2
    · exact packed_4_6_part7_check_3
    · exact packed_4_6_part7_check_4
    · exact packed_4_6_part7_check_5
    · exact packed_4_6_part7_check_6
    · exact packed_4_6_part7_check_7
    · exact packed_4_6_part7_check_8
    · exact packed_4_6_part7_check_9
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part7_checked
end Erdos151.Order67.RankTwelveSupport
