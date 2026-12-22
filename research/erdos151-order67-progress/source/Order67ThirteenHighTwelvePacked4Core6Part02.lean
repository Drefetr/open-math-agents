import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part2_rows_0 : List (Nat × Nat) := [(9079730800672,4), (9076408910848,4), (8972325226561,3), (9076478183489,67), (8972325160992,3), (9079732963393,101), (9076478117920,4), (9079834675265,101), (9079732897824,118), (9076476019712,4), (9079837853761,5), (9079834609696,6)]

private theorem packed_4_6_part2_check_0 :
    packed_4_6_part2_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_1 : List (Nat × Nat) := [(9079730799616,4), (9076408877056,4), (9076478185537,67), (9079732965441,67), (9076478183456,67), (9079834677313,5), (9079732963360,4), (9076478116864,4), (9079837855809,5), (9079834675232,6), (9079732896768,4), (9076475985920,4)]

private theorem packed_4_6_part2_check_1 :
    packed_4_6_part2_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_2 : List (Nat × Nat) := [(9076476020802,66), (9076478117954,66), (9079732897858,66), (9076476020800,66), (9076478183490,67), (9079732963394,4), (9076478117952,4), (9079834675266,5), (9079732897856,4), (9076476020736,4), (9076478185538,67), (9079732965442,67)]

private theorem packed_4_6_part2_check_2 :
    packed_4_6_part2_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_3 : List (Nat × Nat) := [(9076478183488,67), (9079834677314,5), (9079732963392,4), (9076478117888,4), (9079837855810,5), (9079834675264,6), (9079732897792,4), (9076476018688,4), (9006614610977,1), (9077481571361,65), (9077548680225,65), (9006615659553,1)]

private theorem packed_4_6_part2_check_3 :
    packed_4_6_part2_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_4 : List (Nat × Nat) := [(9077482619937,65), (9006682768417,1), (9077549728801,65), (9006614610976,1), (9079764321313,65), (9077481571360,65), (9077551825953,65), (9079766418465,65), (9077548680224,65), (9006615692321,2), (9077482652705,66), (9077549761569,4)]

private theorem packed_4_6_part2_check_4 :
    packed_4_6_part2_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_5 : List (Nat × Nat) := [(9079764354081,4), (9077482619936,4), (9006684898337,3), (9077551858721,4), (9079766451233,101), (9077549728800,4), (9079835657249,5), (9079764321312,4), (9077481571328,4), (9077551924257,67), (9079766516769,4), (9077551825952,4)]

private theorem packed_4_6_part2_check_5 :
    packed_4_6_part2_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_6 : List (Nat × Nat) := [(9079835722785,5), (9079766418464,4), (9077548680192,4), (9006615693345,2), (9077482653729,66), (9006682802209,2), (9077549762593,66), (9006615692320,2), (9079764355105,66), (9077482652704,66), (9006684899361,3), (9077551859745,4)]

private theorem packed_4_6_part2_check_6 :
    packed_4_6_part2_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_7 : List (Nat × Nat) := [(9079766452257,101), (9077549761568,4), (9079835658273,5), (9079764354080,4), (9077482619904,4), (9006684964897,3), (9077551925281,67), (9006684898336,3), (9079766517793,101), (9077551858720,4), (9079835723809,101), (9079766451232,118)]

private theorem packed_4_6_part2_check_7 :
    packed_4_6_part2_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_8 : List (Nat × Nat) := [(9077549728768,4), (9079837886497,5), (9079835657248,6), (9079764321280,4), (9077481570304,4), (9077551927329,67), (9079766519841,67), (9077551924256,67), (9079835725857,5), (9079766516768,4), (9077551825920,4), (9079837888545,5)]

private theorem packed_4_6_part2_check_8 :
    packed_4_6_part2_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_9 : List (Nat × Nat) := [(9079835722784,6), (9079766418432,4), (9077548679168,4), (9077549762625,66), (9077551859777,66), (9079766452289,66), (9077549762592,66), (9077551925313,67), (9079766517825,4), (9077551859744,4), (9079835723841,5), (9079766452256,4)]

private theorem packed_4_6_part2_check_9 :
    packed_4_6_part2_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_10 : List (Nat × Nat) := [(9077549761536,4), (9077551927361,67), (9079766519873,67), (9077551925280,67), (9079835725889,5), (9079766517792,4), (9077551858688,4), (9079837888577,5), (9079835723808,6), (9079766451200,4), (9077549727744,4), (9040974349345,12)]

private theorem packed_4_6_part2_check_10 :
    packed_4_6_part2_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part2_rows_11 : List (Nat × Nat) := [(9078555313185,84), (9078622422049,84), (9040975397921,1), (9078556361761,20), (9041042506785,1), (9078623470625,20), (9040974349344,1), (9079797875745,20), (9078555313184,20), (9078625567777,20), (9079799972897,20), (9078622422048,20)]

private theorem packed_4_6_part2_check_11 :
    packed_4_6_part2_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part2_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part2_rows_0,
  packed_4_6_part2_rows_1,
  packed_4_6_part2_rows_2,
  packed_4_6_part2_rows_3,
  packed_4_6_part2_rows_4,
  packed_4_6_part2_rows_5,
  packed_4_6_part2_rows_6,
  packed_4_6_part2_rows_7,
  packed_4_6_part2_rows_8,
  packed_4_6_part2_rows_9,
  packed_4_6_part2_rows_10,
  packed_4_6_part2_rows_11]

theorem packed_4_6_part2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part2_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part2_check_0
    · exact packed_4_6_part2_check_1
    · exact packed_4_6_part2_check_2
    · exact packed_4_6_part2_check_3
    · exact packed_4_6_part2_check_4
    · exact packed_4_6_part2_check_5
    · exact packed_4_6_part2_check_6
    · exact packed_4_6_part2_check_7
    · exact packed_4_6_part2_check_8
    · exact packed_4_6_part2_check_9
    · exact packed_4_6_part2_check_10
    · exact packed_4_6_part2_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part2_checked
end Erdos151.Order67.RankTwelveSupport
