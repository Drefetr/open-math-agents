import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part1_rows_0 : List (Nat × Nat) := [(12378232095777,1), (12373868971040,1), (12373939225633,1), (12378234192929,1), (12373936079904,1), (12236431099937,2), (12373870053409,2), (12236500371489,3), (12378372704289,4), (12373939327009,3), (12378372706337,4), (12236431099969,2)]

private theorem packed_4_0_part1_check_0 :
    packed_4_0_part1_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_1 : List (Nat × Nat) := [(12373870053441,2), (12236498208833,2), (12373937162305,2), (12236431099936,2), (12378232129601,2), (12373870053408,2), (12236500371521,3), (12378372704321,4), (12236500373569,3), (12373939327041,3), (12236500371488,3), (12378372706369,4)]

private theorem packed_4_0_part1_check_1 :
    packed_4_0_part1_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_2 : List (Nat × Nat) := [(12378372837441,4), (12378372704288,4), (12373939327105,3), (12378234294401,3), (12373939327008,3), (12378372706433,4), (12378372837505,4), (12378372706336,4), (12373937162306,2), (12373939259458,2), (12378234226754,2), (12373937162304,2)]

private theorem packed_4_0_part1_check_2 :
    packed_4_0_part1_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_3 : List (Nat × Nat) := [(12373939327042,3), (12378372706370,4), (12373939327106,3), (12378234294402,3), (12373939327040,3), (12378372706434,4), (12378372837506,4), (12378372706368,4), (13333794161697,1), (13471233115169,1), (13473380598817,1), (13333795244065,2)]

private theorem packed_4_0_part1_check_3 :
    packed_4_0_part1_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_4 : List (Nat × Nat) := [(13471234197537,2), (13336011933729,3), (13477884266529,4), (13473450952737,3), (13477884332065,4), (13473381681217,2), (13473450952769,3), (13477884332097,4), (14433305789473,1), (14570744742945,1), (14572892226593,1), (14433306838049,1)]

private theorem packed_4_0_part1_check_4 :
    packed_4_0_part1_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_5 : List (Nat × Nat) := [(14570745791521,1), (14435454321697,1), (14572893275169,1), (14433305789472,1), (14577188242465,1), (14570744742944,1), (14572960384033,1), (14577255351329,1), (14572892226592,1), (14433306871841,2), (14570745825313,2), (14435523561505,3)]

private theorem packed_4_0_part1_check_5 :
    packed_4_0_part1_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_6 : List (Nat × Nat) := [(14577395894305,4), (14572962580513,3), (14577395959841,4), (14433306871873,2), (14570745825345,2), (14435454355521,2), (14572893308993,2), (14433306871840,2), (14577188276289,2), (14570745825312,2), (14435523561537,3), (14577395894337,4)]

private theorem packed_4_0_part1_check_6 :
    packed_4_0_part1_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_7 : List (Nat × Nat) := [(14435523627073,3), (14572962580545,3), (14435523561504,3), (14577395959873,4), (14577396090945,4), (14577395894304,4), (14572962582593,3), (14577257549889,3), (14572962580512,3), (14577395961921,4), (14577396092993,4), (14577395959840,4)]

private theorem packed_4_0_part1_check_7 :
    packed_4_0_part1_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_8 : List (Nat × Nat) := [(14572893308994,2), (14572960417858,2), (14577255385154,2), (14572893308992,2), (14572962580546,3), (14577395959874,4), (14572962582594,3), (14577257549890,3), (14572962580544,3), (14577395961922,4), (14577396092994,4), (14577395959872,4)]

private theorem packed_4_0_part1_check_8 :
    packed_4_0_part1_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_9 : List (Nat × Nat) := [(15532783862817,1), (15670222816289,1), (15672370299937,1), (15532817417249,1), (15670256370721,1), (15534964900897,1), (15672403854369,1), (15532783862816,1), (15676698821665,1), (15670222816288,1), (15672470963233,1), (15676765930529,1)]

private theorem packed_4_0_part1_check_9 :
    packed_4_0_part1_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_10 : List (Nat × Nat) := [(15672370299936,1), (15532818498593,2), (15670257452065,2), (15535035188257,3), (15676907521057,4), (15672474207265,3), (15676907586593,4), (15532818499617,2), (15670257453089,2), (15534965983265,2), (15672404936737,2), (15532818498592,2)]

private theorem packed_4_0_part1_check_10 :
    packed_4_0_part1_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part1_rows_11 : List (Nat × Nat) := [(15676699904033,2), (15670257452064,2), (15535035189281,3), (15676907522081,4), (15535035254817,3), (15672474208289,3), (15535035188256,3), (15676907587617,4), (15676907718689,4), (15676907521056,4), (15672474210337,3), (15676769177633,3)]

private theorem packed_4_0_part1_check_11 :
    packed_4_0_part1_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part1_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part1_rows_0,
  packed_4_0_part1_rows_1,
  packed_4_0_part1_rows_2,
  packed_4_0_part1_rows_3,
  packed_4_0_part1_rows_4,
  packed_4_0_part1_rows_5,
  packed_4_0_part1_rows_6,
  packed_4_0_part1_rows_7,
  packed_4_0_part1_rows_8,
  packed_4_0_part1_rows_9,
  packed_4_0_part1_rows_10,
  packed_4_0_part1_rows_11]

theorem packed_4_0_part1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part1_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part1_check_0
    · exact packed_4_0_part1_check_1
    · exact packed_4_0_part1_check_2
    · exact packed_4_0_part1_check_3
    · exact packed_4_0_part1_check_4
    · exact packed_4_0_part1_check_5
    · exact packed_4_0_part1_check_6
    · exact packed_4_0_part1_check_7
    · exact packed_4_0_part1_check_8
    · exact packed_4_0_part1_check_9
    · exact packed_4_0_part1_check_10
    · exact packed_4_0_part1_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part1_checked
end Erdos151.Order67.RankTwelveSupport
