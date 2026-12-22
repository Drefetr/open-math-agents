import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part5_rows_0 : List (Nat × Nat) := [(9079837957313,5), (9079837923360,4), (9079836836864,4), (10177061356577,1), (10177063553057,3), (10179347351585,4), (10177061390401,2), (10177063553089,3), (10179347351617,4), (10177063555137,3), (10179278147649,3), (10177063553056,3)]

private theorem packed_4_1_part5_check_0 :
    packed_4_1_part5_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_1 : List (Nat × Nat) := [(10179347353665,4), (10179349516353,4), (10179347351584,4), (11276571935777,1), (11276575179809,3), (11278858978337,4), (11276573018145,2), (11276575180833,3), (11278858979361,4), (11276575182881,3), (11278789775393,3), (11276575179808,3)]

private theorem packed_4_1_part5_check_1 :
    packed_4_1_part5_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_2 : List (Nat × Nat) := [(11278858981409,4), (11278861144097,4), (11278858978336,4), (12376083563553,1), (12376084612129,1), (12376086709281,1), (12378301301793,1), (12376083563552,1), (12376086807585,3), (12378370606113,4), (12376084645921,2), (12376086808609,3)]

private theorem packed_4_1_part5_check_2 :
    packed_4_1_part5_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_3 : List (Nat × Nat) := [(12378370607137,4), (12376086810657,3), (12378301403169,3), (12376086807584,3), (12378370609185,4), (12378372771873,4), (12378370606112,4), (12376084645953,2), (12376086743105,2), (12378301335617,2), (12376084645920,2), (12376086808641,3)]

private theorem packed_4_1_part5_check_3 :
    packed_4_1_part5_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_4 : List (Nat × Nat) := [(12378370607169,4), (12376086810689,3), (12378301403201,3), (12376086808608,3), (12378370609217,4), (12378372771905,5), (12378370607136,4), (12376086810753,5), (12378301403265,3), (12376086810656,3), (12378370609281,67), (12378301403168,3)]

private theorem packed_4_1_part5_check_4 :
    packed_4_1_part5_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_5 : List (Nat × Nat) := [(12376086807552,3), (12378372771969,4), (12378370609184,4), (12378372839553,5), (12378372771872,4), (12378370606080,4), (9078723085345,10), (9078724133921,10), (9078726231073,10), (9079803118625,9), (9078723085344,10), (9078724166689,1)]

private theorem packed_4_1_part5_check_5 :
    packed_4_1_part5_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_6 : List (Nat × Nat) := [(9078726263841,1), (9079803151393,1), (9078724133920,1), (9078726329377,49), (9079803216929,1), (9078726231072,1), (9079836869665,65), (9079803118624,1), (9078723085312,1), (9078724167713,2), (9078726330401,3), (9079836870689,4)]

private theorem packed_4_1_part5_check_6 :
    packed_4_1_part5_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_7 : List (Nat × Nat) := [(9078726332449,10), (9079803220001,3), (9078726329376,3), (9079836872737,4), (9079837924385,4), (9079836869664,4), (9078724167745,10), (9078726264897,2), (9079803152449,2), (9078724167712,2), (9078726330433,3), (9079836870721,4)]

private theorem packed_4_1_part5_check_7 :
    packed_4_1_part5_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_8 : List (Nat × Nat) := [(9078726332481,10), (9079803220033,3), (9078726330400,3), (9079836872769,4), (9079837924417,7), (9079836870688,4), (9078726332545,10), (9079803220097,9), (9078726332448,10), (9079836872833,67), (9079803220000,3), (9078726329344,3)]

private theorem packed_4_1_part5_check_8 :
    packed_4_1_part5_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_9 : List (Nat × Nat) := [(9079837924481,4), (9079836872736,4), (9079837957345,6), (9079837924384,4), (9079836869632,4), (9078724167746,10), (9078726264898,10), (9079803152450,9), (9078724167744,10), (9078726330434,50), (9079803217986,2), (9078726264896,2)]

private theorem packed_4_1_part5_check_9 :
    packed_4_1_part5_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_10 : List (Nat × Nat) := [(9079836870722,66), (9079803152448,2), (9078724167680,2), (9078726332482,10), (9079803220034,3), (9078726330432,3), (9079836872770,4), (9079837924418,4), (9079836870720,4), (9078726332546,10), (9079803220098,9), (9078726332480,10)]

private theorem packed_4_1_part5_check_10 :
    packed_4_1_part5_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part5_rows_11 : List (Nat × Nat) := [(9079836872834,67), (9079803220032,3), (9078726330368,3), (9079837924482,4), (9079836872768,4), (9079837957346,6), (9079837924416,4), (9079836870656,4), (9078726332548,5), (9079803220100,5), (9078726332544,6), (9079836872836,84)]

private theorem packed_4_1_part5_check_11 :
    packed_4_1_part5_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part5_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part5_rows_0,
  packed_4_1_part5_rows_1,
  packed_4_1_part5_rows_2,
  packed_4_1_part5_rows_3,
  packed_4_1_part5_rows_4,
  packed_4_1_part5_rows_5,
  packed_4_1_part5_rows_6,
  packed_4_1_part5_rows_7,
  packed_4_1_part5_rows_8,
  packed_4_1_part5_rows_9,
  packed_4_1_part5_rows_10,
  packed_4_1_part5_rows_11]

theorem packed_4_1_part5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part5_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part5_check_0
    · exact packed_4_1_part5_check_1
    · exact packed_4_1_part5_check_2
    · exact packed_4_1_part5_check_3
    · exact packed_4_1_part5_check_4
    · exact packed_4_1_part5_check_5
    · exact packed_4_1_part5_check_6
    · exact packed_4_1_part5_check_7
    · exact packed_4_1_part5_check_8
    · exact packed_4_1_part5_check_9
    · exact packed_4_1_part5_check_10
    · exact packed_4_1_part5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part5_checked
end Erdos151.Order67.RankTwelveSupport
