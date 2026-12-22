import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part5_rows_0 : List (Nat × Nat) := [(250829345947648,1), (250792838692864,1), (250793947105313,12), (250829380585505,2), (250793947104288,2), (250830487881761,2), (250829380584480,2), (250793947071488,2), (250830522484769,3), (250830523566113,3), (250830522483744,3), (250830523599905,4)]

private theorem packed_3_0_part5_check_0 :
    packed_3_0_part5_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_1 : List (Nat × Nat) := [(250830523565088,3), (250830522450944,3), (250793947105345,12), (250829380585537,13), (250793947105312,12), (250830487881793,2), (250829380585504,2), (250793947104256,2), (250830522484801,50), (250830487881760,2), (250829380584448,2), (250793947070464,2)]

private theorem packed_3_0_part5_check_1 :
    packed_3_0_part5_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_2 : List (Nat × Nat) := [(250830523566145,3), (250830522484768,3), (250830523599937,13), (250830523566112,3), (250830522483712,3), (250830523600993,4), (250830523599904,5), (250830523565056,3), (250830522449920,3), (250793947105346,4), (250829380585538,4), (250793947105344,5)]

private theorem packed_3_0_part5_check_2 :
    packed_3_0_part5_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_3 : List (Nat × Nat) := [(250830487881794,4), (250829380585536,5), (250793947105280,6), (250830522484802,50), (250830487881792,2), (250829380585472,2), (250793947103232,2), (250830523566146,50), (250830522484800,50), (250830487881728,2), (250829380583424,2), (250793947037696,2)]

private theorem packed_3_0_part5_check_3 :
    packed_3_0_part5_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_4 : List (Nat × Nat) := [(250830523599938,4), (250830523566144,3), (250830522484736,3), (250830523600994,4), (250830523599936,5), (250830523566080,3), (250830522482688,3), (250830523601027,5), (250830523600992,6), (250830523599872,7), (250830523564032,3), (250830522417152,3)]

private theorem packed_3_0_part5_check_4 :
    packed_3_0_part5_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_5 : List (Nat × Nat) := [(181490320180257,4), (181490353734689,66), (181559073211425,67), (181490320180256,5), (181490354783265,1), (181559074260001,1), (181490353734688,1), (181561221743649,1), (181559073211424,1), (181490320180224,1), (181490354816033,33), (181559074292769,1)]

private theorem packed_3_0_part5_check_5 :
    packed_3_0_part5_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_6 : List (Nat × Nat) := [(181490354783264,1), (181561221776417,1), (181559074260000,1), (181490353734656,1), (181561288885281,49), (181561221743648,1), (181559073211392,1), (181490320179200,1), (181490354817057,2), (181559074293793,2), (181490354816032,2), (181561288886305,3)]

private theorem packed_3_0_part5_check_6 :
    packed_3_0_part5_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_7 : List (Nat × Nat) := [(181561290983457,3), (181561288885280,3), (181490354817089,65), (181559074293825,33), (181490354817056,2), (181561221777473,2), (181559074293792,2), (181490354816000,2), (181561288886337,3), (181561290983489,3), (181561288886304,3), (181561291049025,65)]

private theorem packed_3_0_part5_check_7 :
    packed_3_0_part5_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_8 : List (Nat × Nat) := [(181561290983456,3), (181561288885248,3), (181490354817090,4), (181559074293826,67), (181490354817088,5), (181561221777474,2), (181559074293824,2), (181490354817024,2), (181561288886338,50), (181561221777472,2), (181559074293760,2), (181490354814976,2)]

private theorem packed_3_0_part5_check_8 :
    packed_3_0_part5_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_9 : List (Nat × Nat) := [(181561290983490,3), (181561288886336,3), (181561291049026,66), (181561290983488,3), (181561288886272,3), (181561291051074,4), (181561291049024,5), (181561290983424,3), (181561288884224,3), (216673618527265,4), (216674692269089,66), (216743411745825,67)]

private theorem packed_3_0_part5_check_9 :
    packed_3_0_part5_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_10 : List (Nat × Nat) := [(216673618527264,5), (216674725823521,1), (216743445300257,1), (216674692269088,1), (216745592783905,1), (216743411745824,1), (216673618527232,1), (216674726872097,33), (216743446348833,1), (216674725823520,1), (216745593832481,1), (216743445300256,1)]

private theorem packed_3_0_part5_check_10 :
    packed_3_0_part5_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part5_rows_11 : List (Nat × Nat) := [(216674692269056,1), (216745660941345,49), (216745592783904,1), (216743411745792,1), (216673618526208,1), (216674726904865,2), (216743446381601,2), (216674726872096,2), (216745660974113,3), (216745663071265,3), (216745660941344,3), (216674726905889,65)]

private theorem packed_3_0_part5_check_11 :
    packed_3_0_part5_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part5_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part5_rows_0,
  packed_3_0_part5_rows_1,
  packed_3_0_part5_rows_2,
  packed_3_0_part5_rows_3,
  packed_3_0_part5_rows_4,
  packed_3_0_part5_rows_5,
  packed_3_0_part5_rows_6,
  packed_3_0_part5_rows_7,
  packed_3_0_part5_rows_8,
  packed_3_0_part5_rows_9,
  packed_3_0_part5_rows_10,
  packed_3_0_part5_rows_11]

theorem packed_3_0_part5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part5_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part5_check_0
    · exact packed_3_0_part5_check_1
    · exact packed_3_0_part5_check_2
    · exact packed_3_0_part5_check_3
    · exact packed_3_0_part5_check_4
    · exact packed_3_0_part5_check_5
    · exact packed_3_0_part5_check_6
    · exact packed_3_0_part5_check_7
    · exact packed_3_0_part5_check_8
    · exact packed_3_0_part5_check_9
    · exact packed_3_0_part5_check_10
    · exact packed_3_0_part5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part5_checked
end Erdos151.Order67.RankTwelveSupport
