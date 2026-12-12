import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part1_rows_0 : List (Nat × Nat) := [(9079835725857,4), (9079837888545,4), (9079835722784,4), (9077549762625,2), (9077551925313,3), (9079835723841,4), (9077551927361,3), (9079766519873,3), (9077551925280,3), (9079835725889,4), (9079837888577,4), (9079835723808,4)]

private theorem packed_4_1_part1_check_0 :
    packed_4_1_part1_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_1 : List (Nat × Nat) := [(9040974349345,1), (9078555313185,11), (9078622422049,1), (9040975397921,1), (9078556361761,1), (9041042506785,1), (9078623470625,1), (9040974349344,1), (9079797875745,1), (9078555313184,1), (9078625567777,1), (9079799972897,1)]

private theorem packed_4_1_part1_check_1 :
    packed_4_1_part1_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_2 : List (Nat × Nat) := [(9078622422048,1), (9041044636705,3), (9079836705825,4), (9078625666081,3), (9079836771361,4), (9040975431713,2), (9078556395553,2), (9041044637729,3), (9079836706849,4), (9041044703265,3), (9078625667105,3), (9041044636704,3)]

private theorem packed_4_1_part1_check_2 :
    packed_4_1_part1_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_3 : List (Nat × Nat) := [(9079836772385,4), (9079837919265,4), (9079836705824,4), (9078625669153,3), (9079800074273,3), (9078625666080,3), (9079836774433,4), (9079837921313,4), (9079836771360,4), (9040975431745,2), (9078556395585,11), (9041042540609,2)]

private theorem packed_4_1_part1_check_3 :
    packed_4_1_part1_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_4 : List (Nat × Nat) := [(9078623504449,2), (9040975431712,2), (9079797909569,2), (9078556395552,2), (9041044637761,3), (9079836706881,4), (9041044703297,3), (9078625667137,3), (9041044637728,3), (9079836772417,4), (9079837919297,4), (9079836706848,4)]

private theorem packed_4_1_part1_check_4 :
    packed_4_1_part1_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_5 : List (Nat × Nat) := [(9041044705345,5), (9078625669185,53), (9041044703264,3), (9079800074305,3), (9078625667104,3), (9041044636672,3), (9079836774465,4), (9079837921345,4), (9079836772384,4), (9079837957185,5), (9079837919264,4), (9079836705792,4)]

private theorem packed_4_1_part1_check_5 :
    packed_4_1_part1_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_6 : List (Nat × Nat) := [(9078625669249,5), (9079800074369,3), (9078625669152,3), (9079836774529,67), (9079800074272,3), (9078625666048,3), (9079837921409,4), (9079836774432,4), (9079837957249,5), (9079837921312,4), (9079836771328,4), (9078623504450,2)]

private theorem packed_4_1_part1_check_6 :
    packed_4_1_part1_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_7 : List (Nat × Nat) := [(9078625601602,2), (9079800006722,2), (9078623504448,2), (9078625667138,3), (9079836772418,4), (9078625669186,3), (9079800074306,3), (9078625667136,3), (9079836774466,4), (9079837921346,4), (9079836772416,4), (9078625669250,5)]

private theorem packed_4_1_part1_check_7 :
    packed_4_1_part1_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_8 : List (Nat × Nat) := [(9079800074370,3), (9078625669184,3), (9079836774530,67), (9079800074304,3), (9078625667072,3), (9079837921410,4), (9079836774464,4), (9079837957250,5), (9079837921344,4), (9079836772352,4), (10037407810593,1), (10174846764065,1)]

private theorem packed_4_1_part1_check_8 :
    packed_4_1_part1_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_9 : List (Nat × Nat) := [(10174913872929,1), (10037477050401,3), (10179345188897,4), (10174916069409,3), (10179345254433,4), (10037407844417,2), (10174846797889,2), (10037477050433,3), (10179345188929,4), (10037477115969,3), (10174916069441,3), (10037477050400,3)]

private theorem packed_4_1_part1_check_9 :
    packed_4_1_part1_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_10 : List (Nat × Nat) := [(10179345254465,4), (10179349448769,4), (10179345188896,4), (10174916071489,3), (10179211038785,3), (10174916069408,3), (10179345256513,4), (10179349450817,4), (10179345254432,4), (10174913906754,2), (10174916069442,3), (10179345254466,4)]

private theorem packed_4_1_part1_check_10 :
    packed_4_1_part1_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part1_rows_11 : List (Nat × Nat) := [(10174916071490,3), (10179211038786,3), (10174916069440,3), (10179345256514,4), (10179349450818,4), (10179345254464,4), (11136918389793,1), (11274357343265,1), (11274424452129,1), (11136988677153,3), (11278856815649,4), (11274427696161,3)]

private theorem packed_4_1_part1_check_11 :
    packed_4_1_part1_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part1_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part1_rows_0,
  packed_4_1_part1_rows_1,
  packed_4_1_part1_rows_2,
  packed_4_1_part1_rows_3,
  packed_4_1_part1_rows_4,
  packed_4_1_part1_rows_5,
  packed_4_1_part1_rows_6,
  packed_4_1_part1_rows_7,
  packed_4_1_part1_rows_8,
  packed_4_1_part1_rows_9,
  packed_4_1_part1_rows_10,
  packed_4_1_part1_rows_11]

theorem packed_4_1_part1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part1_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part1_check_0
    · exact packed_4_1_part1_check_1
    · exact packed_4_1_part1_check_2
    · exact packed_4_1_part1_check_3
    · exact packed_4_1_part1_check_4
    · exact packed_4_1_part1_check_5
    · exact packed_4_1_part1_check_6
    · exact packed_4_1_part1_check_7
    · exact packed_4_1_part1_check_8
    · exact packed_4_1_part1_check_9
    · exact packed_4_1_part1_check_10
    · exact packed_4_1_part1_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part1_checked
end Erdos151.Order67.RankTwelveSupport
