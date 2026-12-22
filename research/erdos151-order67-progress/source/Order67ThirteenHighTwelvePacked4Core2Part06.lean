import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part6_rows_0 : List (Nat × Nat) := [(10179278145601,4), (10179347351617,4), (10179278080032,4), (10177063555137,3), (10179278147649,67), (10177063553056,3), (10179347353665,4), (10179278145568,4), (10179349516353,5), (10179347351584,4), (10179278078976,4), (9078723085345,10)]

private theorem packed_4_2_part6_check_0 :
    packed_4_2_part6_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_1 : List (Nat × Nat) := [(9078724133921,10), (9078726231073,10), (9079803118625,148), (9078723085344,10), (9078724166689,33), (9078726263841,1), (9079803151393,65), (9078724133920,1), (9078726329377,49), (9079803216929,65), (9078726231072,1), (9079836869665,81)]

private theorem packed_4_2_part6_check_1 :
    packed_4_2_part6_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_2 : List (Nat × Nat) := [(9079803118624,65), (9078723085312,1), (9078724167713,2), (9078726264865,2), (9079803152417,66), (9078724166688,2), (9078726330401,3), (9079803217953,4), (9079836870689,7), (9079803151392,4), (9078726332449,3), (9079803220001,67)]

private theorem packed_4_2_part6_check_2 :
    packed_4_2_part6_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_3 : List (Nat × Nat) := [(9078726329376,3), (9079836872737,7), (9079803216928,4), (9079837924385,5), (9079836869664,6), (9079803118592,4), (9078724167745,10), (9078726264897,2), (9079803152449,36), (9078724167712,2), (9078726330433,50), (9079803217985,66)]

private theorem packed_4_2_part6_check_3 :
    packed_4_2_part6_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_4 : List (Nat × Nat) := [(9078726264864,2), (9079836870721,66), (9079803152416,66), (9078724166656,2), (9078726332481,3), (9079803220033,67), (9078726330400,3), (9079836872769,4), (9079803217952,4), (9079837924417,6), (9079836870688,4), (9079803151360,4)]

private theorem packed_4_2_part6_check_4 :
    packed_4_2_part6_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_5 : List (Nat × Nat) := [(9078726332545,10), (9079803220097,52), (9078726332448,3), (9079836872833,67), (9079803220000,67), (9078726329344,3), (9079837924481,6), (9079836872736,4), (9079803216896,4), (9079837957345,5), (9079837924384,6), (9079836869632,4)]

private theorem packed_4_2_part6_check_5 :
    packed_4_2_part6_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_6 : List (Nat × Nat) := [(9079803117568,4), (9078724167746,5), (9078726264898,5), (9079803152450,84), (9078724167744,6), (9078726330434,50), (9079803217986,36), (9078726264896,2), (9079836870722,5), (9079803152448,36), (9078724167680,2), (9078726332482,50)]

private theorem packed_4_2_part6_check_6 :
    packed_4_2_part6_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_7 : List (Nat × Nat) := [(9079803220034,1074), (9078726330432,50), (9079836872770,66), (9079803217984,66), (9078726264832,2), (9079837924418,82), (9079836870720,66), (9079803152384,66), (9078724165632,2), (9078726332546,5), (9079803220098,52), (9078726332480,3)]

private theorem packed_4_2_part6_check_7 :
    packed_4_2_part6_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_8 : List (Nat × Nat) := [(9079836872834,67), (9079803220032,67), (9078726330368,3), (9079837924482,5), (9079836872768,4), (9079803217920,4), (9079837957346,5), (9079837924416,6), (9079836870656,4), (9079803150336,4), (9078726332548,5), (9079803220100,84)]

private theorem packed_4_2_part6_check_8 :
    packed_4_2_part6_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_9 : List (Nat × Nat) := [(9078726332544,6), (9079836872836,5), (9079803220096,52), (9078726332416,3), (9079837924484,83), (9079836872832,67), (9079803219968,67), (9078726328320,3), (9079837957348,5), (9079837924480,6), (9079836872704,4), (9079803215872,4)]

private theorem packed_4_2_part6_check_9 :
    packed_4_2_part6_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_10 : List (Nat × Nat) := [(9079837958375,5), (9079837957344,6), (9079837924352,7), (9079836868608,4), (10178135098401,1), (10178135131169,1), (10178137228321,1), (10179311633441,65), (10178135098400,1), (10178135132193,2), (10179311634465,4), (10178137294881,3)]

private theorem packed_4_2_part6_check_10 :
    packed_4_2_part6_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part6_rows_11 : List (Nat × Nat) := [(10179311700001,4), (10179348400161,4), (10179311633440,4), (10178135132225,2), (10178137229377,2), (10179311634497,66), (10178135132192,2), (10178137294913,3), (10179311700033,4), (10179348400193,4), (10179311634464,4), (10178137296961,3)]

private theorem packed_4_2_part6_check_11 :
    packed_4_2_part6_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part6_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part6_rows_0,
  packed_4_2_part6_rows_1,
  packed_4_2_part6_rows_2,
  packed_4_2_part6_rows_3,
  packed_4_2_part6_rows_4,
  packed_4_2_part6_rows_5,
  packed_4_2_part6_rows_6,
  packed_4_2_part6_rows_7,
  packed_4_2_part6_rows_8,
  packed_4_2_part6_rows_9,
  packed_4_2_part6_rows_10,
  packed_4_2_part6_rows_11]

theorem packed_4_2_part6_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part6_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part6_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part6_check_0
    · exact packed_4_2_part6_check_1
    · exact packed_4_2_part6_check_2
    · exact packed_4_2_part6_check_3
    · exact packed_4_2_part6_check_4
    · exact packed_4_2_part6_check_5
    · exact packed_4_2_part6_check_6
    · exact packed_4_2_part6_check_7
    · exact packed_4_2_part6_check_8
    · exact packed_4_2_part6_check_9
    · exact packed_4_2_part6_check_10
    · exact packed_4_2_part6_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part6_checked
end Erdos151.Order67.RankTwelveSupport
