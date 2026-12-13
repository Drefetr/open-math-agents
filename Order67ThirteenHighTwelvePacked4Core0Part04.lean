import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part4_rows_0 : List (Nat × Nat) := [(12376086810656,3), (12378372771969,4), (12378372839553,4), (12378372771872,4), (13475528082465,1), (13475529164833,2), (13475598436385,3), (13477884397601,4), (14575039710241,1), (14575040758817,1), (14575107867681,1), (14577322460193,1)]

private theorem packed_4_0_part4_check_0 :
    packed_4_0_part4_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_1 : List (Nat × Nat) := [(14575039710240,1), (14575040792609,2), (14575110064161,3), (14577396025377,4), (14575040792641,2), (14575107901505,2), (14577322494017,2), (14575040792608,2), (14575110064193,3), (14577396025409,4), (14575110066241,3), (14577324658753,3)]

private theorem packed_4_0_part4_check_1 :
    packed_4_0_part4_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_2 : List (Nat × Nat) := [(14575110064160,3), (14577396027457,4), (14577396095041,4), (14577396025376,4), (15674517783585,1), (15674551338017,1), (15674618446881,1), (15676833039393,1), (15674517783584,1), (15674552419361,2), (15674621690913,3), (15676907652129,4)]

private theorem packed_4_0_part4_check_2 :
    packed_4_0_part4_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_3 : List (Nat × Nat) := [(15674552420385,2), (15674619529249,2), (15676834121761,2), (15674552419360,2), (15674621691937,3), (15676907653153,4), (15674621693985,3), (15676836286497,3), (15674621690912,3), (15676907655201,4), (15676907722785,4), (15676907652128,4)]

private theorem packed_4_0_part4_check_3 :
    packed_4_0_part4_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_4 : List (Nat × Nat) := [(9078723085345,5), (9078724133921,10), (9078726231073,10), (9079803118625,9), (9078723085344,6), (9078724166689,1), (9078726263841,1), (9079803151393,1), (9078724133920,1), (9078726329377,1), (9079803216929,1), (9078726231072,1)]

private theorem packed_4_0_part4_check_4 :
    packed_4_0_part4_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_5 : List (Nat × Nat) := [(9079836869665,1), (9079803118624,1), (9078723085312,1), (9078724167713,2), (9078726332449,3), (9079837924385,4), (9078724167745,10), (9078726264897,2), (9079803152449,2), (9078724167712,2), (9078726332481,3), (9079837924417,4)]

private theorem packed_4_0_part4_check_5 :
    packed_4_0_part4_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_6 : List (Nat × Nat) := [(9078726332545,10), (9079803220097,3), (9078726332448,3), (9079837924481,4), (9079837957345,6), (9079837924384,4), (9078724167746,5), (9078726264898,10), (9079803152450,9), (9078724167744,6), (9078726330434,2), (9079803217986,2)]

private theorem packed_4_0_part4_check_6 :
    packed_4_0_part4_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_7 : List (Nat × Nat) := [(9078726264896,2), (9079836870722,2), (9079803152448,2), (9078724167680,2), (9078726332482,3), (9079837924418,4), (9078726332546,10), (9079803220098,3), (9078726332480,3), (9079837924482,4), (9079837957346,6), (9079837924416,4)]

private theorem packed_4_0_part4_check_7 :
    packed_4_0_part4_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_8 : List (Nat × Nat) := [(9078726332548,5), (9079803220100,9), (9078726332544,6), (9079836872836,3), (9079803220096,3), (9078726332416,3), (9079837924484,4), (9079837957348,6), (9079837924480,4), (9079837958375,5), (9079837957344,6), (9079837924352,4)]

private theorem packed_4_0_part4_check_8 :
    packed_4_0_part4_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_9 : List (Nat × Nat) := [(10178135098401,1), (10178135131169,1), (10178137228321,1), (10179311633441,1), (10178135098400,1), (10178135132225,2), (10178137296961,3), (10179349549121,4), (10178135132226,2), (10178137229378,2), (10179311634498,2), (10178135132224,2)]

private theorem packed_4_0_part4_check_9 :
    packed_4_0_part4_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_10 : List (Nat × Nat) := [(10178137296962,3), (10179349549122,4), (10178137297026,3), (10179311702146,3), (10178137296960,3), (10179349549186,4), (10179349585026,4), (10179349549120,4), (11277645677601,1), (11277646726177,1), (11277648823329,1), (11278823228449,1)]

private theorem packed_4_0_part4_check_10 :
    packed_4_0_part4_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part4_rows_11 : List (Nat × Nat) := [(11277645677600,1), (11277646759969,2), (11277648924705,3), (11278861176865,4), (11277646760001,2), (11277648857153,2), (11278823262273,2), (11277646759968,2), (11277648924737,3), (11278861176897,4), (11277648924801,3), (11278823329921,3)]

private theorem packed_4_0_part4_check_11 :
    packed_4_0_part4_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part4_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part4_rows_0,
  packed_4_0_part4_rows_1,
  packed_4_0_part4_rows_2,
  packed_4_0_part4_rows_3,
  packed_4_0_part4_rows_4,
  packed_4_0_part4_rows_5,
  packed_4_0_part4_rows_6,
  packed_4_0_part4_rows_7,
  packed_4_0_part4_rows_8,
  packed_4_0_part4_rows_9,
  packed_4_0_part4_rows_10,
  packed_4_0_part4_rows_11]

theorem packed_4_0_part4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part4_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part4_check_0
    · exact packed_4_0_part4_check_1
    · exact packed_4_0_part4_check_2
    · exact packed_4_0_part4_check_3
    · exact packed_4_0_part4_check_4
    · exact packed_4_0_part4_check_5
    · exact packed_4_0_part4_check_6
    · exact packed_4_0_part4_check_7
    · exact packed_4_0_part4_check_8
    · exact packed_4_0_part4_check_9
    · exact packed_4_0_part4_check_10
    · exact packed_4_0_part4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part4_checked
end Erdos151.Order67.RankTwelveSupport
