import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part1_rows_0 : List (Nat × Nat) := [(9079698293760,4), (9075404443745,3), (9079699411041,67), (9075404442656,3), (9079833628769,4), (9079699409952,4), (9079837823073,5), (9079833627680,4), (9079699375104,4), (9075403327554,2), (9075404408898,2), (9079699376194,66)]

private theorem packed_4_2_part1_check_0 :
    packed_4_2_part1_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_1 : List (Nat × Nat) := [(9075403327552,2), (9075404442690,3), (9079699409986,4), (9079833627714,4), (9079699376192,4), (9075404443746,3), (9079699411042,67), (9075404442688,3), (9079833628770,4), (9079699409984,4), (9079837823074,5), (9079833627712,4)]

private theorem packed_4_2_part1_check_1 :
    packed_4_2_part1_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_2 : List (Nat × Nat) := [(9079699376128,4), (8972255921185,1), (9076408878113,1), (9076475986977,1), (9079730799649,4), (9079732896801,4), (8972255954977,2), (9076408911905,2), (9079730800673,4), (8972325160993,3), (9079732897825,4), (9079834609697,4)]

private theorem packed_4_2_part1_check_2 :
    packed_4_2_part1_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_3 : List (Nat × Nat) := [(9079730799648,4), (9076478183457,3), (9079732963361,4), (9079834675233,4), (9079732896800,4), (8972255955009,2), (9076408911937,2), (8972323063873,2), (9076476020801,2), (8972255954976,2), (9079730800705,66), (9076408911904,2)]

private theorem packed_4_2_part1_check_3 :
    packed_4_2_part1_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_4 : List (Nat × Nat) := [(8972325161025,3), (9079732897857,4), (9079834609729,4), (9079730800672,4), (8972325226561,3), (9076478183489,3), (8972325160992,3), (9079732963393,4), (9079834675265,4), (9079732897824,4), (9079837853761,5), (9079834609696,4)]

private theorem packed_4_2_part1_check_4 :
    packed_4_2_part1_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_5 : List (Nat × Nat) := [(9079730799616,4), (9076478185537,3), (9079732965441,67), (9076478183456,3), (9079834677313,4), (9079732963360,4), (9079837855809,5), (9079834675232,4), (9079732896768,4), (9076476020802,2), (9076478117954,2), (9079732897858,66)]

private theorem packed_4_2_part1_check_5 :
    packed_4_2_part1_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_6 : List (Nat × Nat) := [(9076476020800,2), (9076478183490,3), (9079732963394,4), (9079834675266,4), (9079732897856,4), (9076478185538,3), (9079732965442,67), (9076478183488,3), (9079834677314,4), (9079732963392,4), (9079837855810,5), (9079834675264,4)]

private theorem packed_4_2_part1_check_6 :
    packed_4_2_part1_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_7 : List (Nat × Nat) := [(9079732897792,4), (9006614610977,1), (9077481571361,1), (9077548680225,1), (9079764321313,4), (9079766418465,4), (9006615692321,2), (9077482652705,2), (9079764354081,4), (9006684898337,3), (9079766451233,4), (9079835657249,4)]

private theorem packed_4_2_part1_check_7 :
    packed_4_2_part1_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_8 : List (Nat × Nat) := [(9079764321312,4), (9077551924257,3), (9079766516769,4), (9079835722785,4), (9079766418464,4), (9006615693345,2), (9077482653729,2), (9006682802209,2), (9077549762593,2), (9006615692320,2), (9079764355105,66), (9077482652704,2)]

private theorem packed_4_2_part1_check_8 :
    packed_4_2_part1_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_9 : List (Nat × Nat) := [(9006684899361,3), (9079766452257,4), (9079835658273,4), (9079764354080,4), (9006684964897,3), (9077551925281,3), (9006684898336,3), (9079766517793,4), (9079835723809,69), (9079766451232,4), (9079837886497,5), (9079835657248,4)]

private theorem packed_4_2_part1_check_9 :
    packed_4_2_part1_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_10 : List (Nat × Nat) := [(9079764321280,4), (9077551927329,3), (9079766519841,67), (9077551924256,3), (9079835725857,4), (9079766516768,4), (9079837888545,5), (9079835722784,4), (9079766418432,4), (9077549762625,2), (9077551859777,2), (9079766452289,66)]

private theorem packed_4_2_part1_check_10 :
    packed_4_2_part1_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part1_rows_11 : List (Nat × Nat) := [(9077549762592,2), (9077551925313,3), (9079766517825,4), (9079835723841,4), (9079766452256,4), (9077551927361,3), (9079766519873,67), (9077551925280,3), (9079835725889,4), (9079766517792,4), (9079837888577,5), (9079835723808,4)]

private theorem packed_4_2_part1_check_11 :
    packed_4_2_part1_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part1_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part1_rows_0,
  packed_4_2_part1_rows_1,
  packed_4_2_part1_rows_2,
  packed_4_2_part1_rows_3,
  packed_4_2_part1_rows_4,
  packed_4_2_part1_rows_5,
  packed_4_2_part1_rows_6,
  packed_4_2_part1_rows_7,
  packed_4_2_part1_rows_8,
  packed_4_2_part1_rows_9,
  packed_4_2_part1_rows_10,
  packed_4_2_part1_rows_11]

theorem packed_4_2_part1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part1_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part1_check_0
    · exact packed_4_2_part1_check_1
    · exact packed_4_2_part1_check_2
    · exact packed_4_2_part1_check_3
    · exact packed_4_2_part1_check_4
    · exact packed_4_2_part1_check_5
    · exact packed_4_2_part1_check_6
    · exact packed_4_2_part1_check_7
    · exact packed_4_2_part1_check_8
    · exact packed_4_2_part1_check_9
    · exact packed_4_2_part1_check_10
    · exact packed_4_2_part1_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part1_checked
end Erdos151.Order67.RankTwelveSupport
