import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part6_rows_0 : List (Nat × Nat) := [(9078657024000,4), (9078657058882,84), (9078659156034,36), (9079801055298,5), (9078657058880,36), (9078659221570,1074), (9079801120834,66), (9078659156032,66), (9079836805186,82), (9079801055296,66), (9078657058816,66), (9078659223618,67)]

private theorem packed_4_6_part6_check_0 :
    packed_4_6_part6_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_1 : List (Nat × Nat) := [(9079801122882,67), (9078659221568,67), (9079836807234,5), (9079801120832,4), (9078659155968,4), (9079837922370,5), (9079836805184,6), (9079801055232,4), (9078657056768,4), (9078659223682,84), (9079801122946,67), (9078659223616,67)]

private theorem packed_4_6_part6_check_1 :
    packed_4_6_part6_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_2 : List (Nat × Nat) := [(9079836807298,83), (9079801122880,67), (9078659221504,67), (9079837922434,5), (9079836807232,6), (9079801120768,4), (9078659153920,4), (9079837957282,5), (9079837922368,6), (9079836805120,7), (9079801053184,4), (9077615789089,65)]

private theorem packed_4_6_part6_check_2 :
    packed_4_6_part6_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_3 : List (Nat × Nat) := [(9077616837665,65), (9077618934817,65), (9079768515617,81), (9077615789088,65), (9077616870433,66), (9077618967585,4), (9079768548385,5), (9077616837664,4), (9077619033121,67), (9079768613921,5), (9077618934816,4), (9079835788321,5)]

private theorem packed_4_6_part6_check_3 :
    packed_4_6_part6_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_4 : List (Nat × Nat) := [(9079768515616,6), (9077615789056,4), (9077616871457,66), (9077618968609,66), (9079768549409,82), (9077616870432,66), (9077619034145,67), (9079768614945,5), (9077618967584,4), (9079835789345,5), (9079768548384,6), (9077616837632,4)]

private theorem packed_4_6_part6_check_4 :
    packed_4_6_part6_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_5 : List (Nat × Nat) := [(9077619036193,67), (9079768616993,83), (9077619033120,67), (9079835791393,5), (9079768613920,6), (9077618934784,4), (9079837890593,5), (9079835788320,6), (9079768515584,7), (9077615788032,4), (9078689530913,84), (9078690579489,20)]

private theorem packed_4_6_part6_check_5 :
    packed_4_6_part6_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_6 : List (Nat × Nat) := [(9078692676641,20), (9079802070049,5), (9078689530912,20), (9078690612257,1057), (9078692709409,65), (9079802102817,65), (9078690579488,65), (9078692774945,1073), (9079802168353,65), (9078692676640,65), (9079836836897,81), (9079802070048,65)]

private theorem packed_4_6_part6_check_6 :
    packed_4_6_part6_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_7 : List (Nat × Nat) := [(9078689530880,65), (9078690613281,66), (9078692710433,66), (9079802103841,66), (9078690612256,66), (9078692775969,67), (9079802169377,4), (9078692709408,4), (9079836837921,5), (9079802102816,4), (9078690579456,4), (9078692778017,67)]

private theorem packed_4_6_part6_check_7 :
    packed_4_6_part6_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_8 : List (Nat × Nat) := [(9079802171425,67), (9078692774944,67), (9079836839969,5), (9079802168352,4), (9078692676608,4), (9079837923361,5), (9079836836896,6), (9079802070016,4), (9078689529856,4), (9078690613313,84), (9078692710465,66), (9079802103873,66)]

private theorem packed_4_6_part6_check_8 :
    packed_4_6_part6_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_9 : List (Nat × Nat) := [(9078690613280,66), (9078692776001,1074), (9079802169409,66), (9078692710432,66), (9079836837953,82), (9079802103840,66), (9078690612224,66), (9078692778049,67), (9079802171457,67), (9078692775968,67), (9079836840001,5), (9079802169376,4)]

private theorem packed_4_6_part6_check_9 :
    packed_4_6_part6_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_10 : List (Nat × Nat) := [(9078692709376,4), (9079837923393,5), (9079836837920,6), (9079802102784,4), (9078690578432,4), (9078692778113,84), (9079802171521,67), (9078692778016,67), (9079836840065,83), (9079802171424,67), (9078692774912,67), (9079837923457,5)]

private theorem packed_4_6_part6_check_10 :
    packed_4_6_part6_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part6_rows_11 : List (Nat × Nat) := [(9079836839968,6), (9079802168320,4), (9078692675584,4), (9079837957313,5), (9079837923360,6), (9079836836864,7), (9079802068992,4), (9078723085345,84), (9078724133921,148), (9078726231073,148), (9079803118625,84), (9078723085344,100)]

private theorem packed_4_6_part6_check_11 :
    packed_4_6_part6_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part6_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part6_rows_0,
  packed_4_6_part6_rows_1,
  packed_4_6_part6_rows_2,
  packed_4_6_part6_rows_3,
  packed_4_6_part6_rows_4,
  packed_4_6_part6_rows_5,
  packed_4_6_part6_rows_6,
  packed_4_6_part6_rows_7,
  packed_4_6_part6_rows_8,
  packed_4_6_part6_rows_9,
  packed_4_6_part6_rows_10,
  packed_4_6_part6_rows_11]

theorem packed_4_6_part6_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part6_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part6_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part6_check_0
    · exact packed_4_6_part6_check_1
    · exact packed_4_6_part6_check_2
    · exact packed_4_6_part6_check_3
    · exact packed_4_6_part6_check_4
    · exact packed_4_6_part6_check_5
    · exact packed_4_6_part6_check_6
    · exact packed_4_6_part6_check_7
    · exact packed_4_6_part6_check_8
    · exact packed_4_6_part6_check_9
    · exact packed_4_6_part6_check_10
    · exact packed_4_6_part6_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part6_checked
end Erdos151.Order67.RankTwelveSupport
