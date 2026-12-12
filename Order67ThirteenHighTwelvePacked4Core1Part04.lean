import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part4_rows_0 : List (Nat × Nat) := [(9079836805153,4), (9078657058881,2), (9078659221569,3), (9079836805185,4), (9078659223617,3), (9079801122881,3), (9078659221536,3), (9079836807233,4), (9079837922369,8), (9079836805152,4), (9078657058882,2), (9078659156034,2)]

private theorem packed_4_1_part4_check_0 :
    packed_4_1_part4_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_1 : List (Nat × Nat) := [(9079801055298,2), (9078657058880,2), (9078659221570,3), (9079836805186,4), (9078659223618,3), (9079801122882,3), (9078659221568,3), (9079836807234,4), (9079837922370,4), (9079836805184,4), (9078659223682,5), (9079801122946,3)]

private theorem packed_4_1_part4_check_1 :
    packed_4_1_part4_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_2 : List (Nat × Nat) := [(9078659223616,3), (9079836807298,67), (9079801122880,3), (9078659221504,3), (9079837922434,4), (9079836807232,4), (9079837957282,5), (9079837922368,4), (9079836805120,4), (10175987647521,1), (10175989811265,3), (10179346303041,4)]

private theorem packed_4_1_part4_check_2 :
    packed_4_1_part4_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_3 : List (Nat × Nat) := [(10175987648578,2), (10175989811266,3), (10179346303042,4), (10175989813314,3), (10179244593218,3), (10175989811264,3), (10179346305090,4), (10179349483586,4), (10179346303040,4), (11275499242529,1), (11275501439009,3), (11278857930785,4)]

private theorem packed_4_1_part4_check_3 :
    packed_4_1_part4_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_4 : List (Nat × Nat) := [(11275499276353,2), (11275501439041,3), (11278857930817,4), (11275501441089,3), (11278756220993,3), (11275501439008,3), (11278857932865,4), (11278861111361,4), (11278857930784,4), (12375010870305,1), (12375010903073,1), (12375013000225,1)]

private theorem packed_4_1_part4_check_4 :
    packed_4_1_part4_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_5 : List (Nat × Nat) := [(12378267780129,1), (12375010870304,1), (12375013066785,3), (12378369558561,4), (12375010904129,2), (12375013066817,3), (12378369558593,4), (12375013068865,3), (12378267848769,3), (12375013066784,3), (12378369560641,4), (12378372739137,6)]

private theorem packed_4_1_part4_check_5 :
    packed_4_1_part4_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_6 : List (Nat × Nat) := [(12378369558560,4), (12375010904130,2), (12375013001282,2), (12378267781186,2), (12375010904128,2), (12375013066818,3), (12378369558594,4), (12375013068866,3), (12378267848770,3), (12375013066816,3), (12378369560642,4), (12378372739138,4)]

private theorem packed_4_1_part4_check_6 :
    packed_4_1_part4_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_7 : List (Nat × Nat) := [(12378369558592,4), (12375013068930,5), (12378267848834,3), (12375013068864,3), (12378369560706,67), (12378267848768,3), (12375013066752,3), (12378372739202,4), (12378369560640,4), (12378372838530,5), (12378372739136,4), (12378369558528,4)]

private theorem packed_4_1_part4_check_7 :
    packed_4_1_part4_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_8 : List (Nat × Nat) := [(9077615789089,1), (9077619033121,3), (9079835788321,4), (9077616871457,2), (9077619034145,3), (9079835789345,4), (9077619036193,3), (9079768616993,3), (9077619033120,3), (9079835791393,4), (9079837890593,4), (9079835788320,4)]

private theorem packed_4_1_part4_check_8 :
    packed_4_1_part4_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_9 : List (Nat × Nat) := [(9078689530913,1), (9078690579489,1), (9078692676641,1), (9079802070049,1), (9078689530912,1), (9078692774945,3), (9079836836897,4), (9078690613281,2), (9078692775969,3), (9079836837921,4), (9078692778017,3), (9079802171425,3)]

private theorem packed_4_1_part4_check_9 :
    packed_4_1_part4_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_10 : List (Nat × Nat) := [(9078692774944,3), (9079836839969,4), (9079837923361,4), (9079836836896,4), (9078690613313,2), (9078692710465,2), (9079802103873,2), (9078690613280,2), (9078692776001,3), (9079836837953,4), (9078692778049,3), (9079802171457,3)]

private theorem packed_4_1_part4_check_10 :
    packed_4_1_part4_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part4_rows_11 : List (Nat × Nat) := [(9078692775968,3), (9079836840001,4), (9079837923393,8), (9079836837920,4), (9078692778113,5), (9079802171521,3), (9078692778016,3), (9079836840065,67), (9079802171424,3), (9078692774912,3), (9079837923457,4), (9079836839968,4)]

private theorem packed_4_1_part4_check_11 :
    packed_4_1_part4_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part4_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part4_rows_0,
  packed_4_1_part4_rows_1,
  packed_4_1_part4_rows_2,
  packed_4_1_part4_rows_3,
  packed_4_1_part4_rows_4,
  packed_4_1_part4_rows_5,
  packed_4_1_part4_rows_6,
  packed_4_1_part4_rows_7,
  packed_4_1_part4_rows_8,
  packed_4_1_part4_rows_9,
  packed_4_1_part4_rows_10,
  packed_4_1_part4_rows_11]

theorem packed_4_1_part4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part4_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part4_check_0
    · exact packed_4_1_part4_check_1
    · exact packed_4_1_part4_check_2
    · exact packed_4_1_part4_check_3
    · exact packed_4_1_part4_check_4
    · exact packed_4_1_part4_check_5
    · exact packed_4_1_part4_check_6
    · exact packed_4_1_part4_check_7
    · exact packed_4_1_part4_check_8
    · exact packed_4_1_part4_check_9
    · exact packed_4_1_part4_check_10
    · exact packed_4_1_part4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part4_checked
end Erdos151.Order67.RankTwelveSupport
