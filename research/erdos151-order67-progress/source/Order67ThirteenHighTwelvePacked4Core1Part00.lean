import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part0_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,1), (8937895134241,1), (9075334087713,1), (9075401196577,1), (4539916813345,3), (9079831462945,4), (8937965421601,3), (9079833560097,4), (9075404440609,3), (9079833625633,4)]

private theorem packed_4_1_part0_check_0 :
    packed_4_1_part0_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_1 : List (Nat × Nat) := [(4537702221857,2), (8935748732961,2), (9073187686433,2), (4539916814369,3), (9079831463969,4), (4539918911521,5), (8937965422625,3), (4539916813344,3), (9079833561121,4), (9079837755425,5), (9079831462944,4), (8937965488161,3)]

private theorem packed_4_1_part0_check_1 :
    packed_4_1_part0_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_2 : List (Nat × Nat) := [(9075404441633,3), (8937965421600,3), (9079833626657,4), (9079837820961,4), (9079833560096,4), (9075404443681,3), (9079699410977,3), (9075404440608,3), (9079833628705,4), (9079837823009,4), (9079833625632,4), (8937896216641,2)]

private theorem packed_4_1_part0_check_2 :
    packed_4_1_part0_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_3 : List (Nat × Nat) := [(9075335170113,2), (8937965422657,3), (9079833561153,4), (8937965488193,3), (9075404441665,3), (8937965422624,3), (9079833626689,4), (9079837820993,4), (9079833561120,4), (9075404443713,3), (9079699411009,3), (9075404441632,3)]

private theorem packed_4_1_part0_check_3 :
    packed_4_1_part0_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_4 : List (Nat × Nat) := [(9079833628737,4), (9079837823041,4), (9079833626656,4), (9075402278978,2), (9075404441666,3), (9079833626690,4), (9075404443714,3), (9079699411010,3), (9075404441664,3), (9079833628738,4), (9079837823042,4), (9079833626688,4)]

private theorem packed_4_1_part0_check_4 :
    packed_4_1_part0_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_5 : List (Nat × Nat) := [(8937929737249,1), (9075368690721,1), (9075403293729,1), (8937965455393,3), (9079833593889,4), (9075404442657,3), (9079833627681,4), (8937929771073,2), (9075368724545,2), (8937965455425,3), (9079833593921,4), (8937965489217,3)]

private theorem packed_4_1_part0_check_5 :
    packed_4_1_part0_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_6 : List (Nat × Nat) := [(9075404442689,3), (8937965455392,3), (9079833627713,4), (9079837822017,4), (9079833593888,4), (9075404443745,3), (9079699411041,3), (9075404442656,3), (9079833628769,4), (9079837823073,4), (9079833627680,4), (9075403327554,2)]

private theorem packed_4_1_part0_check_6 :
    packed_4_1_part0_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_7 : List (Nat × Nat) := [(9075404442690,3), (9079833627714,4), (9075404443746,3), (9079699411042,3), (9075404442688,3), (9079833628770,4), (9079837823074,4), (9079833627712,4), (8972255921185,1), (9076408878113,1), (9076475986977,1), (8972325160993,3)]

private theorem packed_4_1_part0_check_7 :
    packed_4_1_part0_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_8 : List (Nat × Nat) := [(9079834609697,4), (9076478183457,3), (9079834675233,4), (8972255955009,2), (9076408911937,2), (8972325161025,3), (9079834609729,4), (8972325226561,3), (9076478183489,3), (8972325160992,3), (9079834675265,4), (9079837853761,4)]

private theorem packed_4_1_part0_check_8 :
    packed_4_1_part0_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_9 : List (Nat × Nat) := [(9079834609696,4), (9076478185537,3), (9079732965441,3), (9076478183456,3), (9079834677313,4), (9079837855809,4), (9079834675232,4), (9076476020802,2), (9076478183490,3), (9079834675266,4), (9076478185538,3), (9079732965442,3)]

private theorem packed_4_1_part0_check_9 :
    packed_4_1_part0_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_10 : List (Nat × Nat) := [(9076478183488,3), (9079834677314,4), (9079837855810,4), (9079834675264,4), (9006614610977,1), (9077481571361,1), (9077548680225,1), (9006684898337,3), (9079835657249,4), (9077551924257,3), (9079835722785,4), (9006615693345,2)]

private theorem packed_4_1_part0_check_10 :
    packed_4_1_part0_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part0_rows_11 : List (Nat × Nat) := [(9077482653729,2), (9006684899361,3), (9079835658273,4), (9006684964897,3), (9077551925281,3), (9006684898336,3), (9079835723809,4), (9079837886497,4), (9079835657248,4), (9077551927329,3), (9079766519841,3), (9077551924256,3)]

private theorem packed_4_1_part0_check_11 :
    packed_4_1_part0_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part0_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part0_rows_0,
  packed_4_1_part0_rows_1,
  packed_4_1_part0_rows_2,
  packed_4_1_part0_rows_3,
  packed_4_1_part0_rows_4,
  packed_4_1_part0_rows_5,
  packed_4_1_part0_rows_6,
  packed_4_1_part0_rows_7,
  packed_4_1_part0_rows_8,
  packed_4_1_part0_rows_9,
  packed_4_1_part0_rows_10,
  packed_4_1_part0_rows_11]

theorem packed_4_1_part0_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part0_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part0_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part0_check_0
    · exact packed_4_1_part0_check_1
    · exact packed_4_1_part0_check_2
    · exact packed_4_1_part0_check_3
    · exact packed_4_1_part0_check_4
    · exact packed_4_1_part0_check_5
    · exact packed_4_1_part0_check_6
    · exact packed_4_1_part0_check_7
    · exact packed_4_1_part0_check_8
    · exact packed_4_1_part0_check_9
    · exact packed_4_1_part0_check_10
    · exact packed_4_1_part0_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part0_checked
end Erdos151.Order67.RankTwelveSupport
