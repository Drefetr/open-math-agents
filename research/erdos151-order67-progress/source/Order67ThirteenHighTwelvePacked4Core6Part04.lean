import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part4_rows_0 : List (Nat × Nat) := [(9078625667072,67), (9079837921410,5), (9079836774464,6), (9079800072192,4), (9078625599488,4), (9079837957250,5), (9079837921344,6), (9079836772352,7), (9079800004608,4), (9078623436800,4), (9075403359265,65), (9075403360289,65)]

private theorem packed_4_6_part4_check_0 :
    packed_4_6_part4_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_1 : List (Nat × Nat) := [(9075404409889,65), (9079699377185,81), (9075403359264,65), (9075403360321,66), (9075404409921,4), (9079699377217,5), (9075403360288,4), (9075404442721,67), (9079699410017,5), (9075404409888,4), (9079833627745,5), (9079699377184,6)]

private theorem packed_4_6_part4_check_1 :
    packed_4_6_part4_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_2 : List (Nat × Nat) := [(9075403359232,4), (9075403360322,66), (9075404409922,66), (9079699377218,82), (9075403360320,66), (9075404442722,67), (9079699410018,5), (9075404409920,4), (9079833627746,5), (9079699377216,6), (9075403360256,4), (9075404443747,67)]

private theorem packed_4_6_part4_check_2 :
    packed_4_6_part4_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_3 : List (Nat × Nat) := [(9079699411043,115), (9075404442720,67), (9079833628771,7), (9079699410016,8), (9075404409856,4), (9079837823075,7), (9079833627744,8), (9079699377152,9), (9075403358208,4), (9076477068321,65), (9076477069345,65), (9076478150689,65)]

private theorem packed_4_6_part4_check_3 :
    packed_4_6_part4_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_4 : List (Nat × Nat) := [(9079732930593,81), (9076477068320,65), (9076477069377,66), (9076478150721,4), (9079732930625,5), (9076477069344,4), (9076478184513,67), (9079732964417,5), (9076478150688,4), (9079834676289,5), (9079732930592,6), (9076477068288,4)]

private theorem packed_4_6_part4_check_4 :
    packed_4_6_part4_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_5 : List (Nat × Nat) := [(9076477069378,66), (9076478150722,66), (9079732930626,82), (9076477069376,66), (9076478184514,67), (9079732964418,5), (9076478150720,4), (9079834676290,5), (9079732930624,6), (9076477069312,4), (9076478185570,67), (9079732965474,83)]

private theorem packed_4_6_part4_check_5 :
    packed_4_6_part4_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_6 : List (Nat × Nat) := [(9076478184512,67), (9079834677346,5), (9079732964416,6), (9076478150656,4), (9079837855842,5), (9079834676288,6), (9079732930560,7), (9076477067264,4), (9077550777377,65), (9077550810145,65), (9077551891489,65), (9079766484001,81)]

private theorem packed_4_6_part4_check_6 :
    packed_4_6_part4_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_7 : List (Nat × Nat) := [(9077550777376,65), (9077550811169,66), (9077551892513,4), (9079766485025,5), (9077550810144,4), (9077551926305,67), (9079766518817,5), (9077551891488,4), (9079835724833,5), (9079766484000,6), (9077550777344,4), (9077550811201,66)]

private theorem packed_4_6_part4_check_7 :
    packed_4_6_part4_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_8 : List (Nat × Nat) := [(9077551892545,66), (9079766485057,82), (9077550811168,66), (9077551926337,67), (9079766518849,5), (9077551892512,4), (9079835724865,5), (9079766485024,6), (9077550810112,4), (9077551927393,67), (9079766519905,83), (9077551926304,67)]

private theorem packed_4_6_part4_check_8 :
    packed_4_6_part4_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_9 : List (Nat × Nat) := [(9079835725921,5), (9079766518816,6), (9077551891456,4), (9079837888609,5), (9079835724832,6), (9079766483968,7), (9077550776320,4), (9078624519201,164), (9078624551969,65), (9078625633313,65), (9079800038433,65), (9078624519200,65)]

private theorem packed_4_6_part4_check_9 :
    packed_4_6_part4_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_10 : List (Nat × Nat) := [(9078624552993,1057), (9078625634337,65), (9079800039457,65), (9078624551968,65), (9078625668129,1073), (9079800073249,65), (9078625633312,65), (9079836773409,81), (9079800038432,65), (9078624519168,65), (9078624553025,66), (9078625634369,66)]

private theorem packed_4_6_part4_check_10 :
    packed_4_6_part4_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part4_rows_11 : List (Nat × Nat) := [(9079800039489,66), (9078624552992,66), (9078625668161,67), (9079800073281,4), (9078625634336,4), (9079836773441,5), (9079800039456,4), (9078624551936,4), (9078625669217,52), (9079800074337,67), (9078625668128,67), (9079836774497,5)]

private theorem packed_4_6_part4_check_11 :
    packed_4_6_part4_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part4_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part4_rows_0,
  packed_4_6_part4_rows_1,
  packed_4_6_part4_rows_2,
  packed_4_6_part4_rows_3,
  packed_4_6_part4_rows_4,
  packed_4_6_part4_rows_5,
  packed_4_6_part4_rows_6,
  packed_4_6_part4_rows_7,
  packed_4_6_part4_rows_8,
  packed_4_6_part4_rows_9,
  packed_4_6_part4_rows_10,
  packed_4_6_part4_rows_11]

theorem packed_4_6_part4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part4_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part4_check_0
    · exact packed_4_6_part4_check_1
    · exact packed_4_6_part4_check_2
    · exact packed_4_6_part4_check_3
    · exact packed_4_6_part4_check_4
    · exact packed_4_6_part4_check_5
    · exact packed_4_6_part4_check_6
    · exact packed_4_6_part4_check_7
    · exact packed_4_6_part4_check_8
    · exact packed_4_6_part4_check_9
    · exact packed_4_6_part4_check_10
    · exact packed_4_6_part4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part4_checked
end Erdos151.Order67.RankTwelveSupport
