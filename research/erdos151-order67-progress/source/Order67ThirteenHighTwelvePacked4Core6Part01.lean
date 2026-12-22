import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part1_rows_0 : List (Nat × Nat) := [(9075404376128,4), (9079833626690,5), (9079699343424,4), (9075402278912,4), (9075404443714,67), (9079699411010,67), (9075404441664,67), (9079833628738,5), (9079699408960,4), (9075404376064,4), (9079837823042,5), (9079833626688,6)]

private theorem packed_4_6_part1_check_0 :
    packed_4_6_part1_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_1 : List (Nat × Nat) := [(9079699343360,4), (9075402276864,4), (8937929737249,1), (9075368690721,65), (9075403293729,65), (8937929770017,1), (9075368723489,65), (8937964373025,1), (9075403326497,65), (8937929737248,1), (9079698293793,65), (9075368690720,65)]

private theorem packed_4_6_part1_check_1 :
    packed_4_6_part1_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_2 : List (Nat × Nat) := [(9075404407841,65), (9079699375137,65), (9075403293728,65), (8937929771041,2), (9075368724513,66), (9075403327521,4), (9079698294817,4), (9075368723488,4), (8937965455393,3), (9075404408865,4), (9079699376161,101), (9075403326496,4)]

private theorem packed_4_6_part1_check_2 :
    packed_4_6_part1_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_3 : List (Nat × Nat) := [(9079833593889,5), (9079698293792,4), (9075368690688,4), (9075404442657,67), (9079699409953,4), (9075404407840,4), (9079833627681,5), (9079699375136,4), (9075403293696,4), (8937929771073,2), (9075368724545,66), (8937964374081,2)]

private theorem packed_4_6_part1_check_3 :
    packed_4_6_part1_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_4 : List (Nat × Nat) := [(9075403327553,66), (8937929771040,2), (9079698294849,66), (9075368724512,66), (8937965455425,3), (9075404408897,4), (9079699376193,101), (9075403327520,4), (9079833593921,5), (9079698294816,4), (9075368723456,4), (8937965489217,3)]

private theorem packed_4_6_part1_check_4 :
    packed_4_6_part1_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_5 : List (Nat × Nat) := [(9075404442689,67), (8937965455392,3), (9079699409985,101), (9075404408864,4), (9079833627713,101), (9079699376160,118), (9075403326464,4), (9079837822017,5), (9079833593888,6), (9079698293760,4), (9075368689664,4), (9075404443745,67)]

private theorem packed_4_6_part1_check_5 :
    packed_4_6_part1_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_6 : List (Nat × Nat) := [(9079699411041,67), (9075404442656,67), (9079833628769,5), (9079699409952,4), (9075404407808,4), (9079837823073,5), (9079833627680,6), (9079699375104,4), (9075403292672,4), (9075403327554,66), (9075404408898,66), (9079699376194,66)]

private theorem packed_4_6_part1_check_6 :
    packed_4_6_part1_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_7 : List (Nat × Nat) := [(9075403327552,66), (9075404442690,67), (9079699409986,4), (9075404408896,4), (9079833627714,5), (9079699376192,4), (9075403327488,4), (9075404443746,67), (9079699411042,67), (9075404442688,67), (9079833628770,5), (9079699409984,4)]

private theorem packed_4_6_part1_check_7 :
    packed_4_6_part1_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_8 : List (Nat × Nat) := [(9075404408832,4), (9079837823074,5), (9079833627712,6), (9079699376128,4), (9075403325440,4), (8972255921185,1), (9076408878113,65), (9076475986977,65), (8972255953953,1), (9076408910881,65), (8972323062817,1), (9076476019745,65)]

private theorem packed_4_6_part1_check_8 :
    packed_4_6_part1_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_9 : List (Nat × Nat) := [(8972255921184,1), (9079730799649,65), (9076408878112,65), (9076478116897,65), (9079732896801,65), (9076475986976,65), (8972255954977,2), (9076408911905,66), (9076476020769,4), (9079730800673,4), (9076408910880,4), (8972325160993,3)]

private theorem packed_4_6_part1_check_9 :
    packed_4_6_part1_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_10 : List (Nat × Nat) := [(9076478117921,4), (9079732897825,101), (9076476019744,4), (9079834609697,5), (9079730799648,4), (9076408878080,4), (9076478183457,67), (9079732963361,4), (9076478116896,4), (9079834675233,5), (9079732896800,4), (9076475986944,4)]

private theorem packed_4_6_part1_check_10 :
    packed_4_6_part1_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part1_rows_11 : List (Nat × Nat) := [(8972255955009,2), (9076408911937,66), (8972323063873,2), (9076476020801,66), (8972255954976,2), (9079730800705,66), (9076408911904,66), (8972325161025,3), (9076478117953,4), (9079732897857,101), (9076476020768,4), (9079834609729,5)]

private theorem packed_4_6_part1_check_11 :
    packed_4_6_part1_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part1_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part1_rows_0,
  packed_4_6_part1_rows_1,
  packed_4_6_part1_rows_2,
  packed_4_6_part1_rows_3,
  packed_4_6_part1_rows_4,
  packed_4_6_part1_rows_5,
  packed_4_6_part1_rows_6,
  packed_4_6_part1_rows_7,
  packed_4_6_part1_rows_8,
  packed_4_6_part1_rows_9,
  packed_4_6_part1_rows_10,
  packed_4_6_part1_rows_11]

theorem packed_4_6_part1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part1_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part1_check_0
    · exact packed_4_6_part1_check_1
    · exact packed_4_6_part1_check_2
    · exact packed_4_6_part1_check_3
    · exact packed_4_6_part1_check_4
    · exact packed_4_6_part1_check_5
    · exact packed_4_6_part1_check_6
    · exact packed_4_6_part1_check_7
    · exact packed_4_6_part1_check_8
    · exact packed_4_6_part1_check_9
    · exact packed_4_6_part1_check_10
    · exact packed_4_6_part1_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part1_checked
end Erdos151.Order67.RankTwelveSupport
