import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part2_rows_0 : List (Nat × Nat) := [(9079766451200,4), (9040974349345,1), (9078555313185,1), (9078622422049,1), (9040975397921,1), (9078556361761,1), (9041042506785,1), (9078623470625,1), (9040974349344,1), (9079797875745,65), (9078555313184,1), (9078625567777,1)]

private theorem packed_4_2_part2_check_0 :
    packed_4_2_part2_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_1 : List (Nat × Nat) := [(9079799972897,65), (9078622422048,1), (9040975430689,2), (9078556394529,2), (9079797908513,4), (9041044636705,3), (9079800005665,4), (9079836705825,4), (9079797875744,4), (9078625666081,3), (9079800071201,4), (9079836771361,4)]

private theorem packed_4_2_part2_check_1 :
    packed_4_2_part2_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_2 : List (Nat × Nat) := [(9079799972896,4), (9040975431713,2), (9078556395553,2), (9041042540577,2), (9078623504417,2), (9040975430688,2), (9079797909537,66), (9078556394528,2), (9041044637729,3), (9079800006689,4), (9079836706849,4), (9079797908512,4)]

private theorem packed_4_2_part2_check_2 :
    packed_4_2_part2_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_3 : List (Nat × Nat) := [(9041044703265,3), (9078625667105,3), (9041044636704,3), (9079800072225,4), (9079836772385,135), (9079800005664,4), (9079837919265,7), (9079836705824,4), (9079797875712,4), (9078625669153,3), (9079800074273,67), (9078625666080,3)]

private theorem packed_4_2_part2_check_3 :
    packed_4_2_part2_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_4 : List (Nat × Nat) := [(9079836774433,4), (9079800071200,4), (9079837921313,7), (9079836771360,4), (9079799972864,4), (9040975431745,5), (9078556395585,5), (9041042540609,2), (9078623504449,2), (9040975431712,2), (9079797909569,36), (9078556395552,2)]

private theorem packed_4_2_part2_check_4 :
    packed_4_2_part2_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_5 : List (Nat × Nat) := [(9041044637761,50), (9078625601601,2), (9041042540576,2), (9079800006721,66), (9078623504416,2), (9040975430656,2), (9079836706881,66), (9079797909536,66), (9078556394496,2), (9041044703297,3), (9078625667137,3), (9041044637728,3)]

private theorem packed_4_2_part2_check_5 :
    packed_4_2_part2_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_6 : List (Nat × Nat) := [(9079800072257,4), (9079836772417,4), (9079800006688,4), (9079837919297,5), (9079836706848,4), (9079797908480,4), (9041044705345,5), (9078625669185,3), (9041044703264,3), (9079800074305,67), (9078625667104,3), (9041044636672,3)]

private theorem packed_4_2_part2_check_6 :
    packed_4_2_part2_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_7 : List (Nat × Nat) := [(9079836774465,4), (9079800072224,4), (9079837921345,101), (9079836772384,4), (9079800005632,4), (9079837957185,5), (9079837919264,6), (9079836705792,4), (9079797874688,4), (9078625669249,5), (9079800074369,52), (9078625669152,3)]

private theorem packed_4_2_part2_check_7 :
    packed_4_2_part2_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_8 : List (Nat × Nat) := [(9079836774529,67), (9079800074272,67), (9078625666048,3), (9079837921409,5), (9079836774432,4), (9079800071168,4), (9079837957249,5), (9079837921312,6), (9079836771328,4), (9079799971840,4), (9078623504450,5), (9078625601602,2)]

private theorem packed_4_2_part2_check_8 :
    packed_4_2_part2_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_9 : List (Nat × Nat) := [(9079800006722,36), (9078623504448,2), (9078625667138,50), (9079800072258,66), (9078625601600,2), (9079836772418,66), (9079800006720,66), (9078623504384,2), (9078625669186,3), (9079800074306,67), (9078625667136,3), (9079836774466,4)]

private theorem packed_4_2_part2_check_9 :
    packed_4_2_part2_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_10 : List (Nat × Nat) := [(9079800072256,4), (9079837921346,5), (9079836772416,4), (9079800006656,4), (9078625669250,5), (9079800074370,52), (9078625669184,3), (9079836774530,67), (9079800074304,67), (9078625667072,3), (9079837921410,5), (9079836774464,4)]

private theorem packed_4_2_part2_check_10 :
    packed_4_2_part2_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part2_rows_11 : List (Nat × Nat) := [(9079800072192,4), (9079837957250,5), (9079837921344,6), (9079836772352,4), (9079800004608,4), (10037407810593,1), (10174846764065,1), (10174913872929,1), (10179208872993,4), (10179210970145,4), (10037407844385,2), (10174846797857,2)]

private theorem packed_4_2_part2_check_11 :
    packed_4_2_part2_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part2_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part2_rows_0,
  packed_4_2_part2_rows_1,
  packed_4_2_part2_rows_2,
  packed_4_2_part2_rows_3,
  packed_4_2_part2_rows_4,
  packed_4_2_part2_rows_5,
  packed_4_2_part2_rows_6,
  packed_4_2_part2_rows_7,
  packed_4_2_part2_rows_8,
  packed_4_2_part2_rows_9,
  packed_4_2_part2_rows_10,
  packed_4_2_part2_rows_11]

theorem packed_4_2_part2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part2_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part2_check_0
    · exact packed_4_2_part2_check_1
    · exact packed_4_2_part2_check_2
    · exact packed_4_2_part2_check_3
    · exact packed_4_2_part2_check_4
    · exact packed_4_2_part2_check_5
    · exact packed_4_2_part2_check_6
    · exact packed_4_2_part2_check_7
    · exact packed_4_2_part2_check_8
    · exact packed_4_2_part2_check_9
    · exact packed_4_2_part2_check_10
    · exact packed_4_2_part2_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part2_checked
end Erdos151.Order67.RankTwelveSupport
