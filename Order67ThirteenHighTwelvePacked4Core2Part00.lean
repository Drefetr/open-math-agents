import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part0_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,1), (8937895134241,1), (9075334087713,1), (9075401196577,1), (9079630103585,4), (9079697212449,4), (9079699309601,4), (4537702220833,2), (8935748731937,2), (9073187685409,2)]

private theorem packed_4_2_part0_check_0 :
    packed_4_2_part0_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_1 : List (Nat × Nat) := [(9079630136353,4), (4539916813345,3), (9079697245217,4), (9079831462945,4), (9079630103584,4), (8937965421601,3), (9079699342369,4), (9079833560097,4), (9079697212448,4), (9075404440609,3), (9079699407905,4), (9079833625633,4)]

private theorem packed_4_2_part0_check_1 :
    packed_4_2_part0_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_2 : List (Nat × Nat) := [(9079699309600,4), (4537702221857,2), (8935748732961,2), (9073187686433,2), (4539849705505,2), (8937896216609,2), (4537702220832,2), (9075335170081,2), (8935748731936,2), (9079630137377,66), (9073187685408,2), (4539916814369,3)]

private theorem packed_4_2_part0_check_2 :
    packed_4_2_part0_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_3 : List (Nat × Nat) := [(9079697246241,4), (9079831463969,4), (9079630136352,4), (4539918911521,3), (8937965422625,3), (4539916813344,3), (9079699343393,4), (9079833561121,4), (9079697245216,4), (9079837755425,5), (9079831462944,4), (9079630103552,4)]

private theorem packed_4_2_part0_check_3 :
    packed_4_2_part0_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_4 : List (Nat × Nat) := [(8937965488161,3), (9075404441633,3), (8937965421600,3), (9079699408929,4), (9079833626657,4), (9079699342368,4), (9079837820961,5), (9079833560096,4), (9079697212416,4), (9075404443681,3), (9079699410977,67), (9075404440608,3)]

private theorem packed_4_2_part0_check_4 :
    packed_4_2_part0_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_5 : List (Nat × Nat) := [(9079833628705,4), (9079699407904,4), (9079837823009,5), (9079833625632,4), (9079699309568,4), (8937896216641,2), (9075335170113,2), (8937963325505,2), (9075402278977,2), (8937896216608,2), (9079697246273,66), (9075335170080,2)]

private theorem packed_4_2_part0_check_5 :
    packed_4_2_part0_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_6 : List (Nat × Nat) := [(8937965422657,3), (9079699343425,4), (9079833561153,4), (9079697246240,4), (8937965488193,3), (9075404441665,3), (8937965422624,3), (9079699408961,4), (9079833626689,4), (9079699343392,4), (9079837820993,5), (9079833561120,4)]

private theorem packed_4_2_part0_check_6 :
    packed_4_2_part0_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_7 : List (Nat × Nat) := [(9079697245184,4), (9075404443713,3), (9079699411009,67), (9075404441632,3), (9079833628737,4), (9079699408928,4), (9079837823041,5), (9079833626656,4), (9079699342336,4), (9075402278978,2), (9075404376130,2), (9079699343426,66)]

private theorem packed_4_2_part0_check_7 :
    packed_4_2_part0_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_8 : List (Nat × Nat) := [(9075402278976,2), (9075404441666,3), (9079699408962,4), (9079833626690,4), (9079699343424,4), (9075404443714,3), (9079699411010,67), (9075404441664,3), (9079833628738,4), (9079699408960,4), (9079837823042,5), (9079833626688,4)]

private theorem packed_4_2_part0_check_8 :
    packed_4_2_part0_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_9 : List (Nat × Nat) := [(9079699343360,4), (8937929737249,1), (9075368690721,1), (9075403293729,1), (9079698293793,4), (9079699375137,4), (8937929771041,2), (9075368724513,2), (9079698294817,4), (8937965455393,3), (9079699376161,4), (9079833593889,4)]

private theorem packed_4_2_part0_check_9 :
    packed_4_2_part0_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_10 : List (Nat × Nat) := [(9079698293792,4), (9075404442657,3), (9079699409953,4), (9079833627681,4), (9079699375136,4), (8937929771073,2), (9075368724545,2), (8937964374081,2), (9075403327553,2), (8937929771040,2), (9079698294849,66), (9075368724512,2)]

private theorem packed_4_2_part0_check_10 :
    packed_4_2_part0_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part0_rows_11 : List (Nat × Nat) := [(8937965455425,3), (9079699376193,4), (9079833593921,4), (9079698294816,4), (8937965489217,3), (9075404442689,3), (8937965455392,3), (9079699409985,4), (9079833627713,4), (9079699376160,4), (9079837822017,5), (9079833593888,4)]

private theorem packed_4_2_part0_check_11 :
    packed_4_2_part0_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part0_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part0_rows_0,
  packed_4_2_part0_rows_1,
  packed_4_2_part0_rows_2,
  packed_4_2_part0_rows_3,
  packed_4_2_part0_rows_4,
  packed_4_2_part0_rows_5,
  packed_4_2_part0_rows_6,
  packed_4_2_part0_rows_7,
  packed_4_2_part0_rows_8,
  packed_4_2_part0_rows_9,
  packed_4_2_part0_rows_10,
  packed_4_2_part0_rows_11]

theorem packed_4_2_part0_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part0_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part0_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part0_check_0
    · exact packed_4_2_part0_check_1
    · exact packed_4_2_part0_check_2
    · exact packed_4_2_part0_check_3
    · exact packed_4_2_part0_check_4
    · exact packed_4_2_part0_check_5
    · exact packed_4_2_part0_check_6
    · exact packed_4_2_part0_check_7
    · exact packed_4_2_part0_check_8
    · exact packed_4_2_part0_check_9
    · exact packed_4_2_part0_check_10
    · exact packed_4_2_part0_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part0_checked
end Erdos151.Order67.RankTwelveSupport
