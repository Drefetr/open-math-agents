import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part3_rows_0 : List (Nat × Nat) := [(10179208874017,4), (10037477050401,3), (10179210971169,4), (10179345188897,4), (10179208872992,4), (10174916069409,3), (10179211036705,4), (10179345254433,4), (10179210970144,4), (10037407844417,2), (10174846797889,2), (10037474953281,2)]

private theorem packed_4_2_part3_check_0 :
    packed_4_2_part3_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_1 : List (Nat × Nat) := [(10174913906753,2), (10037407844384,2), (10179208874049,66), (10174846797856,2), (10037477050433,3), (10179210971201,4), (10179345188929,4), (10179208874016,4), (10037477115969,3), (10174916069441,3), (10037477050400,3), (10179211036737,4)]

private theorem packed_4_2_part3_check_1 :
    packed_4_2_part3_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_2 : List (Nat × Nat) := [(10179345254465,4), (10179210971168,4), (10179349448769,5), (10179345188896,4), (10179208872960,4), (10174916071489,3), (10179211038785,67), (10174916069408,3), (10179345256513,4), (10179211036704,4), (10179349450817,5), (10179345254432,4)]

private theorem packed_4_2_part3_check_2 :
    packed_4_2_part3_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_3 : List (Nat × Nat) := [(10179210970112,4), (10174913906754,2), (10174916003906,2), (10179210971202,66), (10174913906752,2), (10174916069442,3), (10179211036738,4), (10179345254466,4), (10179210971200,4), (10174916071490,3), (10179211038786,67), (10174916069440,3)]

private theorem packed_4_2_part3_check_3 :
    packed_4_2_part3_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_4 : List (Nat × Nat) := [(10179345256514,4), (10179211036736,4), (10179349450818,5), (10179345254464,4), (10179210971136,4), (9075403359265,1), (9079699377185,4), (9075403360321,2), (9079699377217,4), (9075404442721,3), (9079699410017,4), (9079833627745,4)]

private theorem packed_4_2_part3_check_4 :
    packed_4_2_part3_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_5 : List (Nat × Nat) := [(9079699377184,4), (9075403360322,2), (9075404409922,2), (9079699377218,66), (9075403360320,2), (9075404442722,3), (9079699410018,4), (9079833627746,4), (9079699377216,4), (9075404443747,3), (9079699411043,67), (9075404442720,3)]

private theorem packed_4_2_part3_check_5 :
    packed_4_2_part3_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_6 : List (Nat × Nat) := [(9079833628771,4), (9079699410016,4), (9079837823075,7), (9079833627744,4), (9079699377152,4), (9076477068321,1), (9079732930593,4), (9076477069377,2), (9079732930625,4), (9076478184513,3), (9079732964417,4), (9079834676289,4)]

private theorem packed_4_2_part3_check_6 :
    packed_4_2_part3_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_7 : List (Nat × Nat) := [(9079732930592,4), (9076477069378,2), (9076478150722,2), (9079732930626,66), (9076477069376,2), (9076478184514,3), (9079732964418,4), (9079834676290,4), (9079732930624,4), (9076478185570,3), (9079732965474,67), (9076478184512,3)]

private theorem packed_4_2_part3_check_7 :
    packed_4_2_part3_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_8 : List (Nat × Nat) := [(9079834677346,4), (9079732964416,4), (9079837855842,5), (9079834676288,4), (9079732930560,4), (9077550777377,1), (9079766484001,4), (9077550811169,2), (9079766485025,4), (9077551926305,3), (9079766518817,4), (9079835724833,81)]

private theorem packed_4_2_part3_check_8 :
    packed_4_2_part3_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_9 : List (Nat × Nat) := [(9079766484000,4), (9077550811201,2), (9077551892545,2), (9079766485057,66), (9077550811168,2), (9077551926337,3), (9079766518849,4), (9079835724865,4), (9079766485024,4), (9077551927393,3), (9079766519905,67), (9077551926304,3)]

private theorem packed_4_2_part3_check_9 :
    packed_4_2_part3_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_10 : List (Nat × Nat) := [(9079835725921,4), (9079766518816,4), (9079837888609,5), (9079835724832,4), (9079766483968,4), (9078624519201,1), (9078624551969,1), (9078625633313,1), (9079800038433,65), (9078624519200,1), (9078624552993,2), (9079800039457,4)]

private theorem packed_4_2_part3_check_10 :
    packed_4_2_part3_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part3_rows_11 : List (Nat × Nat) := [(9078625668129,3), (9079800073249,4), (9079836773409,8), (9079800038432,4), (9078624553025,2), (9078625634369,2), (9079800039489,66), (9078624552992,2), (9078625668161,3), (9079800073281,4), (9079836773441,4), (9079800039456,4)]

private theorem packed_4_2_part3_check_11 :
    packed_4_2_part3_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part3_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part3_rows_0,
  packed_4_2_part3_rows_1,
  packed_4_2_part3_rows_2,
  packed_4_2_part3_rows_3,
  packed_4_2_part3_rows_4,
  packed_4_2_part3_rows_5,
  packed_4_2_part3_rows_6,
  packed_4_2_part3_rows_7,
  packed_4_2_part3_rows_8,
  packed_4_2_part3_rows_9,
  packed_4_2_part3_rows_10,
  packed_4_2_part3_rows_11]

theorem packed_4_2_part3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part3_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part3_check_0
    · exact packed_4_2_part3_check_1
    · exact packed_4_2_part3_check_2
    · exact packed_4_2_part3_check_3
    · exact packed_4_2_part3_check_4
    · exact packed_4_2_part3_check_5
    · exact packed_4_2_part3_check_6
    · exact packed_4_2_part3_check_7
    · exact packed_4_2_part3_check_8
    · exact packed_4_2_part3_check_9
    · exact packed_4_2_part3_check_10
    · exact packed_4_2_part3_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part3_checked
end Erdos151.Order67.RankTwelveSupport
