import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_2_rows_0 : List (Nat × Nat) := [(72603235550241,4), (142971979727905,4), (145171002983457,4), (72637595288609,4), (143006339466273,84), (72603235550240,5), (145205362721825,84), (142971979727904,5), (145274082198561,67), (145171002983456,5), (72638669030433,66), (143007413208097,84)]

private theorem packed_3_2_check_0 :
    packed_3_2_rows_0.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_1 : List (Nat × Nat) := [(72637595288608,5), (145206436463649,340), (143006339466272,101), (72603235550208,6), (145275155940385,1347), (145205362721824,101), (142971979727872,6), (145277303424033,67), (145274082198560,83), (145171002983424,6), (72638702584865,33), (143007446762529,33)]

private theorem packed_3_2_check_1 :
    packed_3_2_rows_1.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_2 : List (Nat × Nat) := [(72638669030432,33), (145206470018081,1), (143007413208096,1), (72637595288576,1), (145275189494817,49), (145206436463648,1), (143006339466240,1), (72603235549184,1), (145277336978465,49), (145275155940384,49), (145205362721792,1), (142971979726848,1)]

private theorem packed_3_2_check_2 :
    packed_3_2_rows_2.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_3 : List (Nat × Nat) := [(145277404087329,65), (145277303424032,49), (145274082198528,49), (145171002982400,1), (72638703633441,65), (143007447811105,33), (72638702584864,33), (145206471066657,33), (143007446762528,33), (72638669030400,33), (145275190543393,49), (145206470018080,1)]

private theorem packed_3_2_check_3 :
    packed_3_2_rows_3.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_4 : List (Nat × Nat) := [(143007413208064,1), (72637595287552,1), (145277338027041,49), (145275189494816,49), (145206436463616,1), (143006339465216,1), (72603235516416,1), (145277405135905,1345), (145277336978464,49), (145275155940352,49), (145205362720768,1), (142971979694080,1)]

private theorem packed_3_2_check_4 :
    packed_3_2_rows_4.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_5 : List (Nat × Nat) := [(145277407233057,65), (145277404087328,81), (145277303424000,49), (145274082197504,49), (145171002949632,1), (72638703666209,4), (143007447843873,84), (72638703633440,5), (145206471099425,2), (143007447811104,2), (72638702584832,2), (145275190576161,50)]

private theorem packed_3_2_check_5 :
    packed_3_2_rows_5.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_6 : List (Nat × Nat) := [(145206471066656,2), (143007446762496,2), (72638669029376,2), (145277338059809,3), (145275190543392,3), (145277405168673,1620), (145277338027040,3), (145275189494784,3), (145277407265825,84), (145277405135904,101), (145277336978432,3), (145275155939328,3)]

private theorem packed_3_2_check_6 :
    packed_3_2_rows_6.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_7 : List (Nat × Nat) := [(145277407331361,4), (145277407233056,5), (145277404087296,6), (145277303422976,3), (145274082164736,3), (72638703667233,4), (143007447844897,84), (72638703666208,5), (145206471100449,1620), (143007447843872,101), (72638703633408,6), (145275190577185,50)]

private theorem packed_3_2_check_7 :
    packed_3_2_rows_7.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_8 : List (Nat × Nat) := [(145206471099424,2), (143007447811072,2), (72638702583808,2), (145277338060833,50), (145275190576160,50), (145206471066624,2), (143007446761472,2), (72638668996608,2), (145277405169697,1620), (145277338059808,3), (145275190543360,3), (145277407266849,1620)]

private theorem packed_3_2_check_8 :
    packed_3_2_rows_8.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_9 : List (Nat × Nat) := [(145277405168672,1893), (145277338027008,3), (145275189493760,3), (145277407332385,84), (145277407265824,101), (145277405135872,118), (145277336977408,3), (145275155906560,3), (145277407334433,4), (145277407331360,5), (145277407233024,6), (145277404086272,7)]

private theorem packed_3_2_check_9 :
    packed_3_2_rows_9.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_10 : List (Nat × Nat) := [(145277303390208,3), (145274081116160,3), (143007447844929,4), (145206471100481,84), (143007447844896,5), (145275190577217,1347), (145206471100448,101), (143007447843840,6), (145277338060865,50), (145275190577184,50), (145206471099392,2), (143007447810048,2)]

private theorem packed_3_2_check_10 :
    packed_3_2_rows_10.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_11 : List (Nat × Nat) := [(145277405169729,1346), (145277338060832,50), (145275190576128,50), (145206471065600,2), (143007446728704,2), (145277407266881,84), (145277405169696,101), (145277338059776,3), (145275190542336,3), (145277407332417,84), (145277407266848,101), (145277405168640,118)]

private theorem packed_3_2_check_11 :
    packed_3_2_rows_11.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_12 : List (Nat × Nat) := [(145277338025984,3), (145275189460992,3), (145277407334465,4), (145277407332384,5), (145277407265792,6), (145277405134848,7), (145277336944640,3), (145275154857984,3), (145206471100482,4), (145275190577218,67), (145206471100480,5), (145277338060866,67)]

private theorem packed_3_2_check_12 :
    packed_3_2_rows_12.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_13 : List (Nat × Nat) := [(145275190577216,83), (145206471100416,6), (145277405169730,66), (145277338060864,50), (145275190577152,50), (145206471098368,2), (145277407266882,66), (145277405169728,82), (145277338060800,50), (145275190575104,50), (145206471032832,2), (145277407332418,4)]

private theorem packed_3_2_check_13 :
    packed_3_2_rows_13.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_14 : List (Nat × Nat) := [(145277407266880,5), (145277405169664,6), (145277338058752,3), (145275190509568,3), (145277407334466,4), (145277407332416,5), (145277407266816,6), (145277405167616,7), (145277337993216,3), (145275188412416,3), (144105851094049,4), (145239722460193,4)]

private theorem packed_3_2_check_14 :
    packed_3_2_rows_14.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_15 : List (Nat × Nat) := [(144106924835873,4), (145240796202017,84), (144105851094048,5), (145276229682209,67), (145239722460192,5), (144106958390305,66), (145240829756449,84), (144106924835872,5), (145276263236641,1347), (145240796202016,101), (144105851094016,6), (145277370532897,67)]

private theorem packed_3_2_check_15 :
    packed_3_2_rows_15.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_16 : List (Nat × Nat) := [(145276229682208,83), (145239722460160,6), (144106959438881,33), (145240830805025,33), (144106958390304,33), (145276264285217,49), (145240829756448,1), (144106924835840,1), (145277371581473,49), (145276263236640,49), (145240796201984,1), (144105851092992,1)]

private theorem packed_3_2_check_16 :
    packed_3_2_rows_16.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_17 : List (Nat × Nat) := [(145277406184481,65), (145277370532896,49), (145276229682176,49), (145239722459136,1), (144106959471649,65), (145240830837793,33), (144106959438880,33), (145276264317985,801), (145240830805024,33), (144106958390272,33), (145277371614241,49), (145276264285216,49)]

private theorem packed_3_2_check_17 :
    packed_3_2_rows_17.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_18 : List (Nat × Nat) := [(145240829756416,1), (144106924834816,1), (145277406217249,1345), (145277371581472,49), (145276263236608,49), (145240796200960,1), (144105851060224,1), (145277407298593,65), (145277406184480,81), (145277370532864,49), (145276229681152,49), (145239722426368,1)]

private theorem packed_3_2_check_18 :
    packed_3_2_rows_18.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_19 : List (Nat × Nat) := [(144106959472673,4), (145240830838817,84), (144106959471648,5), (145276264319009,50), (145240830837792,2), (144106959438848,2), (145277371615265,50), (145276264317984,50), (145240830804992,2), (144106958389248,2), (145277406218273,84), (145277371614240,3)]

private theorem packed_3_2_check_19 :
    packed_3_2_rows_19.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_20 : List (Nat × Nat) := [(145276264285184,3), (145277407299617,84), (145277406217248,101), (145277371581440,3), (145276263235584,3), (145277407333409,4), (145277407298592,5), (145277406184448,6), (145277370531840,3), (145276229648384,3), (144106959472705,4), (145240830838849,84)]

private theorem packed_3_2_check_20 :
    packed_3_2_rows_20.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_21 : List (Nat × Nat) := [(144106959472672,5), (145276264319041,1347), (145240830838816,101), (144106959471616,6), (145277371615297,50), (145276264319008,50), (145240830837760,2), (144106959437824,2), (145277406218305,1346), (145277371615264,50), (145276264317952,50), (145240830803968,2)]

private theorem packed_3_2_check_21 :
    packed_3_2_rows_21.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_22 : List (Nat × Nat) := [(144106958356480,2), (145277407299649,84), (145277406218272,101), (145277371614208,3), (145276264284160,3), (145277407333441,84), (145277407299616,101), (145277406217216,118), (145277371580416,3), (145276263202816,3), (145277407334497,4), (145277407333408,5)]

private theorem packed_3_2_check_22 :
    packed_3_2_rows_22.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_23 : List (Nat × Nat) := [(145277407298560,6), (145277406183424,7), (145277370499072,3), (145276228599808,3), (145240830838850,4), (145276264319042,67), (145240830838848,5), (145277371615298,67), (145276264319040,83), (145240830838784,6), (145277406218306,66), (145277371615296,50)]

private theorem packed_3_2_check_23 :
    packed_3_2_rows_23.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_24 : List (Nat × Nat) := [(145276264318976,50), (145240830836736,2), (145277407299650,66), (145277406218304,82), (145277371615232,50), (145276264316928,50), (145240830771200,2), (145277407333442,4), (145277407299648,5), (145277406218240,6), (145277371613184,3), (145276264251392,3)]

private theorem packed_3_2_check_24 :
    packed_3_2_rows_24.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_25 : List (Nat × Nat) := [(145277407334498,4), (145277407333440,5), (145277407299584,6), (145277406216192,7), (145277371547648,3), (145276262154240,3), (145241869943841,4), (145241903498273,4), (145276296791073,67), (145241869943840,5), (145241904546849,66), (145276297839649,67)]

private theorem packed_3_2_check_25 :
    packed_3_2_rows_25.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_26 : List (Nat × Nat) := [(145241903498272,5), (145277372630049,4), (145276296791072,83), (145241869943808,6), (145241904579617,33), (145276297872417,801), (145241904546848,33), (145277372662817,49), (145276297839648,49), (145241903498240,1), (145277406250017,65), (145277372630048,49)]

private theorem packed_3_2_check_26 :
    packed_3_2_rows_26.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_27 : List (Nat × Nat) := [(145276296791040,49), (145241869942784,1), (145241904580641,65), (145276297873441,801), (145241904579616,33), (145277372663841,801), (145276297872416,801), (145241904546816,33), (145277406251041,65), (145277372662816,49), (145276297839616,49), (145241903497216,1)]

private theorem packed_3_2_check_27 :
    packed_3_2_rows_27.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_28 : List (Nat × Nat) := [(145277407300641,65), (145277406250016,81), (145277372630016,49), (145276296790016,49), (145241869910016,1), (145241904580673,4), (145276297873473,67), (145241904580640,5), (145277372663873,50), (145276297873440,50), (145241904579584,2), (145277406251073,66)]

private theorem packed_3_2_check_28 :
    packed_3_2_rows_28.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_29 : List (Nat × Nat) := [(145277372663840,50), (145276297872384,50), (145241904545792,2), (145277407300673,4), (145277406251040,5), (145277372662784,3), (145276297838592,3), (145277407333473,4), (145277407300640,5), (145277406249984,6), (145277372628992,3), (145276296757248,3)]

private theorem packed_3_2_check_29 :
    packed_3_2_rows_29.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_30 : List (Nat × Nat) := [(145241904580674,4), (145276297873474,67), (145241904580672,5), (145277372663874,4), (145276297873472,83), (145241904580608,6), (145277406251074,66), (145277372663872,50), (145276297873408,50), (145241904578560,2), (145277407300674,66), (145277406251072,82)]

private theorem packed_3_2_check_30 :
    packed_3_2_rows_30.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_31 : List (Nat × Nat) := [(145277372663808,50), (145276297871360,50), (145241904513024,2), (145277407333474,4), (145277407300672,5), (145277406251008,6), (145277372661760,3), (145276297805824,3), (145277407334499,6), (145277407333472,7), (145277407300608,8), (145277406248960,9)]

private theorem packed_3_2_check_31 :
    packed_3_2_rows_31.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

private def packed_3_2_rows_32 : List (Nat × Nat) := [(145277372596224,3)]

private theorem packed_3_2_check_32 :
    packed_3_2_rows_32.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by decide +kernel

def packed_3_2_blocks : List (List (Nat × Nat)) := [
  packed_3_2_rows_0,
  packed_3_2_rows_1,
  packed_3_2_rows_2,
  packed_3_2_rows_3,
  packed_3_2_rows_4,
  packed_3_2_rows_5,
  packed_3_2_rows_6,
  packed_3_2_rows_7,
  packed_3_2_rows_8,
  packed_3_2_rows_9,
  packed_3_2_rows_10,
  packed_3_2_rows_11,
  packed_3_2_rows_12,
  packed_3_2_rows_13,
  packed_3_2_rows_14,
  packed_3_2_rows_15,
  packed_3_2_rows_16,
  packed_3_2_rows_17,
  packed_3_2_rows_18,
  packed_3_2_rows_19,
  packed_3_2_rows_20,
  packed_3_2_rows_21,
  packed_3_2_rows_22,
  packed_3_2_rows_23,
  packed_3_2_rows_24,
  packed_3_2_rows_25,
  packed_3_2_rows_26,
  packed_3_2_rows_27,
  packed_3_2_rows_28,
  packed_3_2_rows_29,
  packed_3_2_rows_30,
  packed_3_2_rows_31,
  packed_3_2_rows_32]

theorem packed_3_2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_2_blocks.flatten) :
    packedCutCheck 3 3204 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 3204 z.1 z.2) = true := by
    simp only [packed_3_2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_2_check_0
    · exact packed_3_2_check_1
    · exact packed_3_2_check_2
    · exact packed_3_2_check_3
    · exact packed_3_2_check_4
    · exact packed_3_2_check_5
    · exact packed_3_2_check_6
    · exact packed_3_2_check_7
    · exact packed_3_2_check_8
    · exact packed_3_2_check_9
    · exact packed_3_2_check_10
    · exact packed_3_2_check_11
    · exact packed_3_2_check_12
    · exact packed_3_2_check_13
    · exact packed_3_2_check_14
    · exact packed_3_2_check_15
    · exact packed_3_2_check_16
    · exact packed_3_2_check_17
    · exact packed_3_2_check_18
    · exact packed_3_2_check_19
    · exact packed_3_2_check_20
    · exact packed_3_2_check_21
    · exact packed_3_2_check_22
    · exact packed_3_2_check_23
    · exact packed_3_2_check_24
    · exact packed_3_2_check_25
    · exact packed_3_2_check_26
    · exact packed_3_2_check_27
    · exact packed_3_2_check_28
    · exact packed_3_2_check_29
    · exact packed_3_2_check_30
    · exact packed_3_2_check_31
    · exact packed_3_2_check_32
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_2_checked
end Erdos151.Order67.RankTwelveSupport
