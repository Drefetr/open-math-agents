import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part5_rows_0 : List (Nat × Nat) := [(9078659156032,2), (9079836805186,66), (9079801055296,66), (9078657058816,2), (9078659223618,3), (9079801122882,67), (9078659221568,3), (9079836807234,4), (9079801120832,4), (9079837922370,5), (9079836805184,4), (9079801055232,4)]

private theorem packed_4_2_part5_check_0 :
    packed_4_2_part5_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_1 : List (Nat × Nat) := [(9078659223682,5), (9079801122946,52), (9078659223616,3), (9079836807298,67), (9079801122880,67), (9078659221504,3), (9079837922434,5), (9079836807232,4), (9079801120768,4), (9079837957282,5), (9079837922368,6), (9079836805120,4)]

private theorem packed_4_2_part5_check_1 :
    packed_4_2_part5_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_2 : List (Nat × Nat) := [(9079801053184,4), (10175987647521,1), (10179244525601,4), (10175987648577,2), (10179244525633,4), (10175989811265,3), (10179244591169,4), (10179346303041,4), (10179244525600,4), (10175987648578,2), (10175989745730,2), (10179244525634,66)]

private theorem packed_4_2_part5_check_2 :
    packed_4_2_part5_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_3 : List (Nat × Nat) := [(10175987648576,2), (10175989811266,3), (10179244591170,4), (10179346303042,4), (10179244525632,4), (10175989813314,3), (10179244593218,67), (10175989811264,3), (10179346305090,4), (10179244591168,4), (10179349483586,5), (10179346303040,4)]

private theorem packed_4_2_part5_check_3 :
    packed_4_2_part5_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_4 : List (Nat × Nat) := [(10179244525568,4), (9077615789089,1), (9079768515617,4), (9077616870433,2), (9079768548385,4), (9077619033121,3), (9079768613921,4), (9079835788321,81), (9079768515616,4), (9077616871457,2), (9077618968609,2), (9079768549409,66)]

private theorem packed_4_2_part5_check_4 :
    packed_4_2_part5_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_5 : List (Nat × Nat) := [(9077616870432,2), (9077619034145,3), (9079768614945,4), (9079835789345,5), (9079768548384,4), (9077619036193,3), (9079768616993,67), (9077619033120,3), (9079835791393,5), (9079768613920,4), (9079837890593,5), (9079835788320,6)]

private theorem packed_4_2_part5_check_5 :
    packed_4_2_part5_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_6 : List (Nat × Nat) := [(9079768515584,4), (9078689530913,1), (9078690579489,1), (9078692676641,1), (9079802070049,65), (9078689530912,1), (9078690612257,2), (9079802102817,4), (9078692774945,3), (9079802168353,4), (9079836836897,9), (9079802070048,4)]

private theorem packed_4_2_part5_check_6 :
    packed_4_2_part5_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_7 : List (Nat × Nat) := [(9078690613281,2), (9078692710433,2), (9079802103841,66), (9078690612256,2), (9078692775969,3), (9079802169377,4), (9079836837921,7), (9079802102816,4), (9078692778017,3), (9079802171425,67), (9078692774944,3), (9079836839969,7)]

private theorem packed_4_2_part5_check_7 :
    packed_4_2_part5_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_8 : List (Nat × Nat) := [(9079802168352,4), (9079837923361,8), (9079836836896,9), (9079802070016,4), (9078690613313,5), (9078692710465,2), (9079802103873,66), (9078690613280,2), (9078692776001,50), (9079802169409,66), (9078692710432,2), (9079836837953,66)]

private theorem packed_4_2_part5_check_8 :
    packed_4_2_part5_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_9 : List (Nat × Nat) := [(9079802103840,66), (9078690612224,2), (9078692778049,3), (9079802171457,67), (9078692775968,3), (9079836840001,4), (9079802169376,4), (9079837923393,5), (9079836837920,4), (9079802102784,4), (9078692778113,5), (9079802171521,67)]

private theorem packed_4_2_part5_check_9 :
    packed_4_2_part5_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_10 : List (Nat × Nat) := [(9078692778016,3), (9079836840065,67), (9079802171424,67), (9078692774912,3), (9079837923457,5), (9079836839968,4), (9079802168320,4), (9079837957313,5), (9079837923360,6), (9079836836864,4), (9079802068992,4), (10177061356577,1)]

private theorem packed_4_2_part5_check_10 :
    packed_4_2_part5_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part5_rows_11 : List (Nat × Nat) := [(10179278079009,4), (10177061390369,2), (10179278080033,4), (10177063553057,3), (10179278145569,4), (10179347351585,4), (10179278079008,4), (10177061390401,2), (10177063487553,2), (10179278080065,66), (10177061390368,2), (10177063553089,3)]

private theorem packed_4_2_part5_check_11 :
    packed_4_2_part5_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part5_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part5_rows_0,
  packed_4_2_part5_rows_1,
  packed_4_2_part5_rows_2,
  packed_4_2_part5_rows_3,
  packed_4_2_part5_rows_4,
  packed_4_2_part5_rows_5,
  packed_4_2_part5_rows_6,
  packed_4_2_part5_rows_7,
  packed_4_2_part5_rows_8,
  packed_4_2_part5_rows_9,
  packed_4_2_part5_rows_10,
  packed_4_2_part5_rows_11]

theorem packed_4_2_part5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part5_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part5_check_0
    · exact packed_4_2_part5_check_1
    · exact packed_4_2_part5_check_2
    · exact packed_4_2_part5_check_3
    · exact packed_4_2_part5_check_4
    · exact packed_4_2_part5_check_5
    · exact packed_4_2_part5_check_6
    · exact packed_4_2_part5_check_7
    · exact packed_4_2_part5_check_8
    · exact packed_4_2_part5_check_9
    · exact packed_4_2_part5_check_10
    · exact packed_4_2_part5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part5_checked
end Erdos151.Order67.RankTwelveSupport
