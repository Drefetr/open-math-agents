import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part3_rows_0 : List (Nat × Nat) := [(9040975430689,33), (9078556394529,1057), (9041042539553,1), (9078623503393,65), (9040975397920,1), (9079797908513,65), (9078556361760,65), (9041044636705,49), (9078625600545,65), (9041042506784,1), (9079800005665,65), (9078623470624,65)]

private theorem packed_4_6_part3_check_0 :
    packed_4_6_part3_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_1 : List (Nat × Nat) := [(9040974349312,1), (9079836705825,81), (9079797875744,65), (9078555313152,65), (9078625666081,1073), (9079800071201,65), (9078625567776,65), (9079836771361,81), (9079799972896,65), (9078622422016,65), (9040975431713,2), (9078556395553,36)]

private theorem packed_4_6_part3_check_1 :
    packed_4_6_part3_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_2 : List (Nat × Nat) := [(9041042540577,2), (9078623504417,66), (9040975430688,2), (9079797909537,66), (9078556394528,66), (9041044637729,3), (9078625601569,4), (9079800006689,4), (9078623503392,4), (9079836706849,5), (9079797908512,4), (9078556361728,4)]

private theorem packed_4_6_part3_check_2 :
    packed_4_6_part3_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_3 : List (Nat × Nat) := [(9041044703265,3), (9078625667105,67), (9041044636704,3), (9079800072225,4), (9078625600544,4), (9079836772385,101), (9079800005664,4), (9078623470592,4), (9079837919265,5), (9079836705824,6), (9079797875712,4), (9078555312128,4)]

private theorem packed_4_6_part3_check_3 :
    packed_4_6_part3_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_4 : List (Nat × Nat) := [(9078625669153,52), (9079800074273,67), (9078625666080,67), (9079836774433,5), (9079800071200,4), (9078625567744,4), (9079837921313,5), (9079836771360,6), (9079799972864,4), (9078622420992,4), (9040975431745,12), (9078556395585,84)]

private theorem packed_4_6_part3_check_4 :
    packed_4_6_part3_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_5 : List (Nat × Nat) := [(9041042540609,2), (9078623504449,36), (9040975431712,2), (9079797909569,36), (9078556395552,36), (9041044637761,50), (9078625601601,66), (9041042540576,2), (9079800006721,66), (9078623504416,66), (9040975430656,2), (9079836706881,82)]

private theorem packed_4_6_part3_check_5 :
    packed_4_6_part3_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_6 : List (Nat × Nat) := [(9079797909536,66), (9078556394496,66), (9041044703297,3), (9078625667137,67), (9041044637728,3), (9079800072257,4), (9078625601568,4), (9079836772417,101), (9079800006688,4), (9078623503360,4), (9079837919297,5), (9079836706848,6)]

private theorem packed_4_6_part3_check_6 :
    packed_4_6_part3_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_7 : List (Nat × Nat) := [(9079797908480,4), (9078556360704,4), (9041044705345,12), (9078625669185,52), (9041044703264,3), (9079800074305,67), (9078625667104,67), (9041044636672,3), (9079836774465,101), (9079800072224,4), (9078625600512,4), (9079837921345,101)]

private theorem packed_4_6_part3_check_7 :
    packed_4_6_part3_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_8 : List (Nat × Nat) := [(9079836772384,118), (9079800005632,4), (9078623469568,4), (9079837957185,5), (9079837919264,6), (9079836705792,7), (9079797874688,4), (9078555279360,4), (9078625669249,84), (9079800074369,52), (9078625669152,52), (9079836774529,83)]

private theorem packed_4_6_part3_check_8 :
    packed_4_6_part3_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_9 : List (Nat × Nat) := [(9079800074272,67), (9078625666048,67), (9079837921409,5), (9079836774432,6), (9079800071168,4), (9078625566720,4), (9079837957249,5), (9079837921312,6), (9079836771328,7), (9079799971840,4), (9078622388224,4), (9078623504450,84)]

private theorem packed_4_6_part3_check_9 :
    packed_4_6_part3_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_10 : List (Nat × Nat) := [(9078625601602,36), (9079800006722,36), (9078623504448,36), (9078625667138,1074), (9079800072258,66), (9078625601600,66), (9079836772418,82), (9079800006720,66), (9078623504384,66), (9078625669186,52), (9079800074306,67), (9078625667136,67)]

private theorem packed_4_6_part3_check_10 :
    packed_4_6_part3_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part3_rows_11 : List (Nat × Nat) := [(9079836774466,5), (9079800072256,4), (9078625601536,4), (9079837921346,5), (9079836772416,6), (9079800006656,4), (9078623502336,4), (9078625669250,84), (9079800074370,52), (9078625669184,52), (9079836774530,83), (9079800074304,67)]

private theorem packed_4_6_part3_check_11 :
    packed_4_6_part3_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part3_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part3_rows_0,
  packed_4_6_part3_rows_1,
  packed_4_6_part3_rows_2,
  packed_4_6_part3_rows_3,
  packed_4_6_part3_rows_4,
  packed_4_6_part3_rows_5,
  packed_4_6_part3_rows_6,
  packed_4_6_part3_rows_7,
  packed_4_6_part3_rows_8,
  packed_4_6_part3_rows_9,
  packed_4_6_part3_rows_10,
  packed_4_6_part3_rows_11]

theorem packed_4_6_part3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part3_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part3_check_0
    · exact packed_4_6_part3_check_1
    · exact packed_4_6_part3_check_2
    · exact packed_4_6_part3_check_3
    · exact packed_4_6_part3_check_4
    · exact packed_4_6_part3_check_5
    · exact packed_4_6_part3_check_6
    · exact packed_4_6_part3_check_7
    · exact packed_4_6_part3_check_8
    · exact packed_4_6_part3_check_9
    · exact packed_4_6_part3_check_10
    · exact packed_4_6_part3_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part3_checked
end Erdos151.Order67.RankTwelveSupport
