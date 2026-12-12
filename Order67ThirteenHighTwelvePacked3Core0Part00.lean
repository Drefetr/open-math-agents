import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part0_rows_0 : List (Nat × Nat) := [(72603235550241,4), (142971979727905,4), (145171002983457,4), (72637595288609,4), (143006339466273,84), (72603235550240,5), (145205362721825,84), (142971979727904,5), (145274082198561,4), (145171002983456,5), (72638669030433,1), (143007413208097,1)]

private theorem packed_3_0_part0_check_0 :
    packed_3_0_part0_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_1 : List (Nat × Nat) := [(72637595288608,1), (145206436463649,26), (143006339466272,1), (72603235550208,1), (145275155940385,1), (145205362721824,1), (142971979727872,1), (145277303424033,1), (145274082198560,1), (145171002983424,1), (72638702584865,33), (143007446762529,1)]

private theorem packed_3_0_part0_check_1 :
    packed_3_0_part0_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_2 : List (Nat × Nat) := [(72638669030432,1), (145206470018081,1), (143007413208096,1), (72637595288576,1), (145275189494817,1), (145206436463648,1), (143006339466240,1), (72603235549184,1), (145277336978465,1), (145275155940384,1), (145205362721792,1), (142971979726848,1)]

private theorem packed_3_0_part0_check_2 :
    packed_3_0_part0_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_3 : List (Nat × Nat) := [(145277404087329,49), (145277303424032,1), (145274082198528,1), (145171002982400,1), (72638703633441,2), (143007447811105,2), (72638702584864,2), (145277405135905,3), (145277407233057,3), (145277404087328,3), (72638703666209,4), (143007447843873,2)]

private theorem packed_3_0_part0_check_3 :
    packed_3_0_part0_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_4 : List (Nat × Nat) := [(72638703633440,2), (145206471099425,2), (143007447811104,2), (72638702584832,2), (145277405168673,3), (145277407265825,3), (145277405135904,3), (145277407331361,4), (145277407233056,3), (145277404087296,3), (72638703667233,4), (143007447844897,84)]

private theorem packed_3_0_part0_check_4 :
    packed_3_0_part0_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_5 : List (Nat × Nat) := [(72638703666208,5), (145206471100449,36), (143007447843872,2), (72638703633408,2), (145275190577185,2), (145206471099424,2), (143007447811072,2), (72638702583808,2), (145277405169697,3), (145277407266849,52), (145277405168672,3), (145277407332385,84)]

private theorem packed_3_0_part0_check_5 :
    packed_3_0_part0_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_6 : List (Nat × Nat) := [(145277407265824,3), (145277405135872,3), (145277407334433,4), (145277407331360,5), (145277407233024,3), (145277404086272,3), (143007447844929,4), (145206471100481,84), (143007447844896,5), (145275190577217,2), (145206471100448,2), (143007447843840,2)]

private theorem packed_3_0_part0_check_6 :
    packed_3_0_part0_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_7 : List (Nat × Nat) := [(145277338060865,2), (145275190577184,2), (145206471099392,2), (143007447810048,2), (145277405169729,3), (145277407266881,3), (145277405169696,3), (145277407332417,84), (145277407266848,3), (145277405168640,3), (145277407334465,4), (145277407332384,5)]

private theorem packed_3_0_part0_check_7 :
    packed_3_0_part0_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_8 : List (Nat × Nat) := [(145277407265792,3), (145277405134848,3), (145206471100482,4), (145275190577218,4), (145206471100480,5), (145277338060866,2), (145275190577216,2), (145206471100416,2), (145277405169730,50), (145277338060864,2), (145275190577152,2), (145206471098368,2)]

private theorem packed_3_0_part0_check_8 :
    packed_3_0_part0_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_9 : List (Nat × Nat) := [(145277407266882,3), (145277405169728,3), (145277407332418,4), (145277407266880,3), (145277405169664,3), (145277407334466,4), (145277407332416,5), (145277407266816,3), (145277405167616,3), (144105851094049,4), (145239722460193,4), (144106924835873,66)]

private theorem packed_3_0_part0_check_9 :
    packed_3_0_part0_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_10 : List (Nat × Nat) := [(145240796202017,84), (144105851094048,5), (145276229682209,66), (145239722460192,5), (144106958390305,1), (145240829756449,1), (144106924835872,1), (145276263236641,1), (145240796202016,1), (144105851094016,1), (145277370532897,1), (145276229682208,1)]

private theorem packed_3_0_part0_check_10 :
    packed_3_0_part0_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part0_rows_11 : List (Nat × Nat) := [(145239722460160,1), (144106959438881,33), (145240830805025,1), (144106958390304,1), (145276264285217,1), (145240829756448,1), (144106924835840,1), (145277371581473,1), (145276263236640,1), (145240796201984,1), (144105851092992,1), (145277406184481,49)]

private theorem packed_3_0_part0_check_11 :
    packed_3_0_part0_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part0_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part0_rows_0,
  packed_3_0_part0_rows_1,
  packed_3_0_part0_rows_2,
  packed_3_0_part0_rows_3,
  packed_3_0_part0_rows_4,
  packed_3_0_part0_rows_5,
  packed_3_0_part0_rows_6,
  packed_3_0_part0_rows_7,
  packed_3_0_part0_rows_8,
  packed_3_0_part0_rows_9,
  packed_3_0_part0_rows_10,
  packed_3_0_part0_rows_11]

theorem packed_3_0_part0_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part0_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part0_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part0_check_0
    · exact packed_3_0_part0_check_1
    · exact packed_3_0_part0_check_2
    · exact packed_3_0_part0_check_3
    · exact packed_3_0_part0_check_4
    · exact packed_3_0_part0_check_5
    · exact packed_3_0_part0_check_6
    · exact packed_3_0_part0_check_7
    · exact packed_3_0_part0_check_8
    · exact packed_3_0_part0_check_9
    · exact packed_3_0_part0_check_10
    · exact packed_3_0_part0_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part0_checked
end Erdos151.Order67.RankTwelveSupport
