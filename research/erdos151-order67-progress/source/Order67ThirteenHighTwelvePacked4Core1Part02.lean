import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part2_rows_0 : List (Nat × Nat) := [(11278856881185,4), (11136919472161,2), (11274358425633,2), (11136988678177,3), (11278856816673,4), (11136988743713,3), (11274427697185,3), (11136988677152,3), (11278856882209,4), (11278861076513,4), (11278856815648,4), (11274427699233,3)]

private theorem packed_4_1_part2_check_0 :
    packed_4_1_part2_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_1 : List (Nat × Nat) := [(11278722666529,3), (11274427696160,3), (11278856884257,4), (11278861078561,4), (11278856881184,4), (11274425534529,2), (11274427697217,3), (11278856882241,4), (11274427699265,3), (11278722666561,3), (11274427697184,3), (11278856884289,4)]

private theorem packed_4_1_part2_check_1 :
    packed_4_1_part2_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_2 : List (Nat × Nat) := [(11278861078593,4), (11278856882208,4), (12236430017569,13), (12373868971041,1), (12373936079905,1), (12236431066145,1), (12373870019617,1), (12236498175009,1), (12373937128481,1), (12236430017568,1), (12378232095777,1), (12373868971040,1)]

private theorem packed_4_1_part2_check_2 :
    packed_4_1_part2_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_3 : List (Nat × Nat) := [(12373939225633,1), (12378234192929,1), (12373936079904,1), (12236500304929,3), (12378368443425,4), (12373939323937,3), (12378368508961,4), (12236431099937,2), (12373870053409,2), (12236500305953,3), (12378368444449,4), (12236500371489,3)]

private theorem packed_4_1_part2_check_3 :
    packed_4_1_part2_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_4 : List (Nat × Nat) := [(12373939324961,3), (12236500304928,3), (12378368509985,4), (12378372704289,4), (12378368443424,4), (12373939327009,3), (12378234294305,3), (12373939323936,3), (12378368512033,4), (12378372706337,4), (12378368508960,4), (12236431099969,13)]

private theorem packed_4_1_part2_check_4 :
    packed_4_1_part2_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_5 : List (Nat × Nat) := [(12373870053441,2), (12236498208833,2), (12373937162305,2), (12236431099936,2), (12378232129601,2), (12373870053408,2), (12236500305985,3), (12378368444481,4), (12236500371521,3), (12373939324993,3), (12236500305952,3), (12378368510017,4)]

private theorem packed_4_1_part2_check_5 :
    packed_4_1_part2_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_6 : List (Nat × Nat) := [(12378372704321,4), (12378368444448,4), (12236500373569,5), (12373939327041,3), (12236500371488,3), (12378234294337,3), (12373939324960,3), (12236500304896,3), (12378368512065,4), (12378372706369,69), (12378368509984,4), (12378372837441,5)]

private theorem packed_4_1_part2_check_6 :
    packed_4_1_part2_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_7 : List (Nat × Nat) := [(12378372704288,4), (12378368443392,4), (12373939327105,5), (12378234294401,3), (12373939327008,3), (12378368512129,67), (12378234294304,3), (12373939323904,3), (12378372706433,4), (12378368512032,4), (12378372837505,5), (12378372706336,4)]

private theorem packed_4_1_part2_check_7 :
    packed_4_1_part2_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_8 : List (Nat × Nat) := [(12378368508928,4), (12373937162306,2), (12373939259458,2), (12378234226754,2), (12373937162304,2), (12373939324994,3), (12378368510018,4), (12373939327042,3), (12378234294338,3), (12373939324992,3), (12378368512066,4), (12378372706370,4)]

private theorem packed_4_1_part2_check_8 :
    packed_4_1_part2_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_9 : List (Nat × Nat) := [(12378368510016,4), (12373939327106,5), (12378234294402,3), (12373939327040,3), (12378368512130,67), (12378234294336,3), (12373939324928,3), (12378372706434,4), (12378368512064,4), (12378372837506,5), (12378372706368,4), (12378368509952,4)]

private theorem packed_4_1_part2_check_9 :
    packed_4_1_part2_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_10 : List (Nat × Nat) := [(9075403359265,1), (9075404442721,3), (9079833627745,4), (9075403360322,2), (9075404442722,3), (9079833627746,4), (9075404443747,3), (9079699411043,3), (9075404442720,3), (9079833628771,4), (9079837823075,4), (9079833627744,4)]

private theorem packed_4_1_part2_check_10 :
    packed_4_1_part2_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part2_rows_11 : List (Nat × Nat) := [(9076477068321,1), (9076478184513,3), (9079834676289,4), (9076477069378,2), (9076478184514,3), (9079834676290,4), (9076478185570,3), (9079732965474,3), (9076478184512,3), (9079834677346,4), (9079837855842,4), (9079834676288,4)]

private theorem packed_4_1_part2_check_11 :
    packed_4_1_part2_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part2_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part2_rows_0,
  packed_4_1_part2_rows_1,
  packed_4_1_part2_rows_2,
  packed_4_1_part2_rows_3,
  packed_4_1_part2_rows_4,
  packed_4_1_part2_rows_5,
  packed_4_1_part2_rows_6,
  packed_4_1_part2_rows_7,
  packed_4_1_part2_rows_8,
  packed_4_1_part2_rows_9,
  packed_4_1_part2_rows_10,
  packed_4_1_part2_rows_11]

theorem packed_4_1_part2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part2_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part2_check_0
    · exact packed_4_1_part2_check_1
    · exact packed_4_1_part2_check_2
    · exact packed_4_1_part2_check_3
    · exact packed_4_1_part2_check_4
    · exact packed_4_1_part2_check_5
    · exact packed_4_1_part2_check_6
    · exact packed_4_1_part2_check_7
    · exact packed_4_1_part2_check_8
    · exact packed_4_1_part2_check_9
    · exact packed_4_1_part2_check_10
    · exact packed_4_1_part2_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part2_checked
end Erdos151.Order67.RankTwelveSupport
