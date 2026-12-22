import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part0_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,65), (8937895134241,1), (9075334087713,20), (9075401196577,65), (4537702188065,1), (8935748699169,1), (9073187652641,65), (4539849671713,1), (8937896182817,1), (4537701139488,1)]

private theorem packed_4_6_part0_check_0 :
    packed_4_6_part0_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_1 : List (Nat × Nat) := [(9075335136289,65), (8935747650592,1), (9079630103585,65), (9073186604064,65), (8937963291681,1), (9075402245153,65), (8937895134240,1), (9079697212449,65), (9075334087712,65), (9075404342305,65), (9079699309601,65), (9075401196576,65)]

private theorem packed_4_6_part0_check_1 :
    packed_4_6_part0_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_2 : List (Nat × Nat) := [(4537702220833,2), (8935748731937,2), (9073187685409,66), (9075335169057,4), (9079630136353,4), (9073187652640,4), (4539916813345,3), (9075402277921,4), (9079697245217,4), (9075335136288,4), (9079831462945,5), (9079630103584,4)]

private theorem packed_4_6_part0_check_2 :
    packed_4_6_part0_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_3 : List (Nat × Nat) := [(9073186604032,4), (8937965421601,3), (9075404375073,4), (9079699342369,4), (9075402245152,4), (9079833560097,5), (9079697212448,4), (9075334087680,4), (9075404440609,67), (9079699407905,4), (9075404342304,4), (9079833625633,5)]

private theorem packed_4_6_part0_check_3 :
    packed_4_6_part0_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_4 : List (Nat × Nat) := [(9079699309600,4), (9075401196544,4), (4537702221857,2), (8935748732961,2), (9073187686433,66), (4539849705505,2), (8937896216609,2), (4537702220832,2), (9075335170081,66), (8935748731936,2), (9079630137377,66), (9073187685408,66)]

private theorem packed_4_6_part0_check_4 :
    packed_4_6_part0_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_5 : List (Nat × Nat) := [(4539916814369,3), (9075402278945,4), (9079697246241,4), (9075335169056,4), (9079831463969,5), (9079630136352,4), (9073187652608,4), (4539918911521,3), (8937965422625,3), (4539916813344,3), (9075404376097,4), (9079699343393,1893)]

private theorem packed_4_6_part0_check_5 :
    packed_4_6_part0_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_6 : List (Nat × Nat) := [(9075402277920,4), (9079833561121,101), (9079697245216,4), (9075335136256,4), (9079837755425,5), (9079831462944,6), (9079630103552,4), (9073186603008,4), (8937965488161,3), (9075404441633,67), (8937965421600,3), (9079699408929,4)]

private theorem packed_4_6_part0_check_6 :
    packed_4_6_part0_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_7 : List (Nat × Nat) := [(9075404375072,4), (9079833626657,101), (9079699342368,4), (9075402245120,4), (9079837820961,5), (9079833560096,6), (9079697212416,4), (9075334086656,4), (9075404443681,67), (9079699410977,67), (9075404440608,67), (9079833628705,5)]

private theorem packed_4_6_part0_check_7 :
    packed_4_6_part0_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_8 : List (Nat × Nat) := [(9079699407904,4), (9075404342272,4), (9079837823009,5), (9079833625632,6), (9079699309568,4), (9075401195520,4), (8937896216641,2), (9075335170113,36), (8937963325505,2), (9075402278977,66), (8937896216608,2), (9079697246273,66)]

private theorem packed_4_6_part0_check_8 :
    packed_4_6_part0_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_9 : List (Nat × Nat) := [(9075335170080,66), (8937965422657,3), (9075404376129,4), (9079699343425,4), (9075402278944,4), (9079833561153,5), (9079697246240,4), (9075335169024,4), (8937965488193,3), (9075404441665,67), (8937965422624,3), (9079699408961,4)]

private theorem packed_4_6_part0_check_9 :
    packed_4_6_part0_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_10 : List (Nat × Nat) := [(9075404376096,4), (9079833626689,101), (9079699343392,4), (9075402277888,4), (9079837820993,5), (9079833561120,6), (9079697245184,4), (9075335135232,4), (9075404443713,52), (9079699411009,67), (9075404441632,67), (9079833628737,5)]

private theorem packed_4_6_part0_check_10 :
    packed_4_6_part0_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part0_rows_11 : List (Nat × Nat) := [(9079699408928,4), (9075404375040,4), (9079837823041,5), (9079833626656,6), (9079699342336,4), (9075402244096,4), (9075402278978,66), (9075404376130,66), (9079699343426,66), (9075402278976,66), (9075404441666,67), (9079699408962,4)]

private theorem packed_4_6_part0_check_11 :
    packed_4_6_part0_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part0_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part0_rows_0,
  packed_4_6_part0_rows_1,
  packed_4_6_part0_rows_2,
  packed_4_6_part0_rows_3,
  packed_4_6_part0_rows_4,
  packed_4_6_part0_rows_5,
  packed_4_6_part0_rows_6,
  packed_4_6_part0_rows_7,
  packed_4_6_part0_rows_8,
  packed_4_6_part0_rows_9,
  packed_4_6_part0_rows_10,
  packed_4_6_part0_rows_11]

theorem packed_4_6_part0_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part0_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part0_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part0_check_0
    · exact packed_4_6_part0_check_1
    · exact packed_4_6_part0_check_2
    · exact packed_4_6_part0_check_3
    · exact packed_4_6_part0_check_4
    · exact packed_4_6_part0_check_5
    · exact packed_4_6_part0_check_6
    · exact packed_4_6_part0_check_7
    · exact packed_4_6_part0_check_8
    · exact packed_4_6_part0_check_9
    · exact packed_4_6_part0_check_10
    · exact packed_4_6_part0_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part0_checked
end Erdos151.Order67.RankTwelveSupport
