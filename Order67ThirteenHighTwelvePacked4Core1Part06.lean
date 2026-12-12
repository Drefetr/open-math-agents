import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part6_rows_0 : List (Nat × Nat) := [(9079803220096,6), (9078726332416,7), (9079837924484,67), (9079836872832,67), (9079803219968,3), (9078726328320,3), (9079837957348,5), (9079837924480,4), (9079836872704,4), (9079837958375,5), (9079837957344,6), (9079837924352,4)]

private theorem packed_4_1_part6_check_0 :
    packed_4_1_part6_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_1 : List (Nat × Nat) := [(9079836868608,4), (10178135098401,1), (10178135131169,1), (10178137228321,1), (10179311633441,1), (10178135098400,1), (10178137294881,3), (10179348400161,4), (10178135132225,2), (10178137294913,3), (10179348400193,4), (10178137296961,6)]

private theorem packed_4_1_part6_check_1 :
    packed_4_1_part6_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_2 : List (Nat × Nat) := [(10179311702081,3), (10178137294880,3), (10179348402241,4), (10179349549121,4), (10179348400160,4), (10178135132226,2), (10178137229378,2), (10179311634498,2), (10178135132224,2), (10178137294914,3), (10179348400194,4), (10178137296962,3)]

private theorem packed_4_1_part6_check_2 :
    packed_4_1_part6_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_3 : List (Nat × Nat) := [(10179311702082,3), (10178137294912,3), (10179348402242,4), (10179349549122,4), (10179348400192,4), (10178137297026,5), (10179311702146,3), (10178137296960,3), (10179348402306,67), (10179311702080,3), (10178137294848,3), (10179349549186,4)]

private theorem packed_4_1_part6_check_3 :
    packed_4_1_part6_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_4 : List (Nat × Nat) := [(10179348402240,4), (10179349585026,5), (10179349549120,4), (10179348400128,4), (11277645677601,1), (11277646726177,1), (11277648823329,1), (11278823228449,1), (11277645677600,1), (11277648921633,3), (11278860026913,4), (11277646759969,2)]

private theorem packed_4_1_part6_check_4 :
    packed_4_1_part6_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_5 : List (Nat × Nat) := [(11277648922657,3), (11278860027937,4), (11277648924705,3), (11278823329825,3), (11277648921632,3), (11278860029985,4), (11278861176865,4), (11278860026912,4), (11277646760001,2), (11277648857153,2), (11278823262273,2), (11277646759968,2)]

private theorem packed_4_1_part6_check_5 :
    packed_4_1_part6_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_6 : List (Nat × Nat) := [(11277648922689,3), (11278860027969,4), (11277648924737,5), (11278823329857,3), (11277648922656,3), (11278860030017,4), (11278861176897,4), (11278860027936,4), (11277648924801,5), (11278823329921,3), (11277648924704,3), (11278860030081,67)]

private theorem packed_4_1_part6_check_6 :
    packed_4_1_part6_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_7 : List (Nat × Nat) := [(11278823329824,3), (11277648921600,3), (11278861176961,4), (11278860029984,4), (11278861212801,5), (11278861176864,4), (11278860026880,4), (12377157305377,11), (12377158353953,11), (12377160451105,11), (12378334856225,10), (12377157305376,11)]

private theorem packed_4_1_part6_check_7 :
    packed_4_1_part6_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_8 : List (Nat × Nat) := [(12377158386721,1), (12377160483873,1), (12378334888993,1), (12377158353952,1), (12377160549409,49), (12378334954529,1), (12377160451104,1), (12378371654689,65), (12378334856224,1), (12377157305344,1), (12377158387745,2), (12377160550433,3)]

private theorem packed_4_1_part6_check_8 :
    packed_4_1_part6_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_9 : List (Nat × Nat) := [(12378371655713,4), (12377160552481,3), (12378334957601,3), (12377160549408,3), (12378371657761,4), (12378372804641,4), (12378371654688,4), (12377158387777,11), (12377160484929,2), (12378334890049,2), (12377158387744,2), (12377160550465,3)]

private theorem packed_4_1_part6_check_9 :
    packed_4_1_part6_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_10 : List (Nat × Nat) := [(12378371655745,4), (12377160552513,11), (12378334957633,3), (12377160550432,3), (12378371657793,4), (12378372804673,7), (12378371655712,4), (12377160552577,11), (12378334957697,3), (12377160552480,3), (12378371657857,67), (12378334957600,3)]

private theorem packed_4_1_part6_check_10 :
    packed_4_1_part6_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part6_rows_11 : List (Nat × Nat) := [(12377160549376,3), (12378372804737,4), (12378371657760,4), (12378372840577,6), (12378372804640,4), (12378371654656,4), (12377158387778,11), (12377160484930,11), (12378334890050,10), (12377158387776,11), (12377160550466,50), (12378334955586,2)]

private theorem packed_4_1_part6_check_11 :
    packed_4_1_part6_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part6_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part6_rows_0,
  packed_4_1_part6_rows_1,
  packed_4_1_part6_rows_2,
  packed_4_1_part6_rows_3,
  packed_4_1_part6_rows_4,
  packed_4_1_part6_rows_5,
  packed_4_1_part6_rows_6,
  packed_4_1_part6_rows_7,
  packed_4_1_part6_rows_8,
  packed_4_1_part6_rows_9,
  packed_4_1_part6_rows_10,
  packed_4_1_part6_rows_11]

theorem packed_4_1_part6_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part6_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part6_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part6_check_0
    · exact packed_4_1_part6_check_1
    · exact packed_4_1_part6_check_2
    · exact packed_4_1_part6_check_3
    · exact packed_4_1_part6_check_4
    · exact packed_4_1_part6_check_5
    · exact packed_4_1_part6_check_6
    · exact packed_4_1_part6_check_7
    · exact packed_4_1_part6_check_8
    · exact packed_4_1_part6_check_9
    · exact packed_4_1_part6_check_10
    · exact packed_4_1_part6_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part6_checked
end Erdos151.Order67.RankTwelveSupport
