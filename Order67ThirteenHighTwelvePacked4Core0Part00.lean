import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part0_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,1), (8937895134241,1), (9075334087713,1), (9075401196577,1), (4537702221857,2), (8935748732961,2), (9073187686433,2), (4539918911521,3), (9079837755425,4), (8937965488161,3)]

private theorem packed_4_0_part0_check_0 :
    packed_4_0_part0_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_1 : List (Nat × Nat) := [(9079837820961,4), (9075404443681,3), (9079837823009,4), (8937896216641,2), (9075335170113,2), (8937965488193,3), (9079837820993,4), (9075404443713,3), (9079837823041,4), (9075402278978,2), (9075404443714,3), (9079837823042,4)]

private theorem packed_4_0_part0_check_1 :
    packed_4_0_part0_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_2 : List (Nat × Nat) := [(8937929737249,1), (9075368690721,1), (9075403293729,1), (8937929771073,2), (9075368724545,2), (8937965489217,3), (9079837822017,4), (9075404443745,3), (9079837823073,4), (9075403327554,2), (9075404443746,3), (9079837823074,4)]

private theorem packed_4_0_part0_check_2 :
    packed_4_0_part0_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_3 : List (Nat × Nat) := [(8972255921185,1), (9076408878113,1), (9076475986977,1), (8972255955009,2), (9076408911937,2), (8972325226561,3), (9079837853761,4), (9076478185537,3), (9079837855809,4), (9076476020802,2), (9076478185538,3), (9079837855810,4)]

private theorem packed_4_0_part0_check_3 :
    packed_4_0_part0_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_4 : List (Nat × Nat) := [(9006614610977,1), (9077481571361,1), (9077548680225,1), (9006615693345,2), (9077482653729,2), (9006684964897,3), (9079837886497,4), (9077551927329,3), (9079837888545,4), (9077549762625,2), (9077551927361,3), (9079837888577,4)]

private theorem packed_4_0_part0_check_4 :
    packed_4_0_part0_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_5 : List (Nat × Nat) := [(9040974349345,1), (9078555313185,1), (9078622422049,1), (9040975397921,1), (9078556361761,1), (9041042506785,1), (9078623470625,1), (9040974349344,1), (9079797875745,1), (9078555313184,1), (9078625567777,1), (9079799972897,1)]

private theorem packed_4_0_part0_check_5 :
    packed_4_0_part0_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_6 : List (Nat × Nat) := [(9078622422048,1), (9040975431713,2), (9078556395553,2), (9041044703265,3), (9079837919265,4), (9078625669153,3), (9079837921313,4), (9040975431745,2), (9078556395585,2), (9041042540609,2), (9078623504449,2), (9040975431712,2)]

private theorem packed_4_0_part0_check_6 :
    packed_4_0_part0_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_7 : List (Nat × Nat) := [(9079797909569,2), (9078556395552,2), (9041044703297,3), (9079837919297,4), (9041044705345,3), (9078625669185,3), (9041044703264,3), (9079837921345,4), (9079837957185,4), (9079837919264,4), (9078625669249,3), (9079800074369,3)]

private theorem packed_4_0_part0_check_7 :
    packed_4_0_part0_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_8 : List (Nat × Nat) := [(9078625669152,3), (9079837921409,4), (9079837957249,4), (9079837921312,4), (9078623504450,2), (9078625601602,2), (9079800006722,2), (9078623504448,2), (9078625669186,3), (9079837921346,4), (9078625669250,3), (9079800074370,3)]

private theorem packed_4_0_part0_check_8 :
    packed_4_0_part0_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_9 : List (Nat × Nat) := [(9078625669184,3), (9079837921410,4), (9079837957250,4), (9079837921344,4), (10037407810593,1), (10174846764065,1), (10174913872929,1), (10037407844417,2), (10174846797889,2), (10037477115969,3), (10179349448769,4), (10174916071489,3)]

private theorem packed_4_0_part0_check_9 :
    packed_4_0_part0_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_10 : List (Nat × Nat) := [(10179349450817,4), (10174913906754,2), (10174916071490,3), (10179349450818,4), (11136918389793,1), (11274357343265,1), (11274424452129,1), (11136919472161,2), (11274358425633,2), (11136988743713,3), (11278861076513,4), (11274427699233,3)]

private theorem packed_4_0_part0_check_10 :
    packed_4_0_part0_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part0_rows_11 : List (Nat × Nat) := [(11278861078561,4), (11274425534529,2), (11274427699265,3), (11278861078593,4), (12236430017569,1), (12373868971041,1), (12373936079905,1), (12236431066145,1), (12373870019617,1), (12236498175009,1), (12373937128481,1), (12236430017568,1)]

private theorem packed_4_0_part0_check_11 :
    packed_4_0_part0_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part0_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part0_rows_0,
  packed_4_0_part0_rows_1,
  packed_4_0_part0_rows_2,
  packed_4_0_part0_rows_3,
  packed_4_0_part0_rows_4,
  packed_4_0_part0_rows_5,
  packed_4_0_part0_rows_6,
  packed_4_0_part0_rows_7,
  packed_4_0_part0_rows_8,
  packed_4_0_part0_rows_9,
  packed_4_0_part0_rows_10,
  packed_4_0_part0_rows_11]

theorem packed_4_0_part0_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part0_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part0_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part0_check_0
    · exact packed_4_0_part0_check_1
    · exact packed_4_0_part0_check_2
    · exact packed_4_0_part0_check_3
    · exact packed_4_0_part0_check_4
    · exact packed_4_0_part0_check_5
    · exact packed_4_0_part0_check_6
    · exact packed_4_0_part0_check_7
    · exact packed_4_0_part0_check_8
    · exact packed_4_0_part0_check_9
    · exact packed_4_0_part0_check_10
    · exact packed_4_0_part0_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part0_checked
end Erdos151.Order67.RankTwelveSupport
