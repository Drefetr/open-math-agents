import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_1_rows_0 : List (Nat × Nat) := [(72603235550241,4), (142971979727905,4), (145171002983457,4), (72637595288609,4), (143006339466273,77), (72603235550240,5), (145205362721825,75), (142971979727904,5), (145274082198561,4), (145171002983456,5), (72638669030433,33), (143007413208097,1)]

private theorem packed_3_1_check_0 :
    packed_3_1_rows_0.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_1 : List (Nat × Nat) := [(72637595288608,1), (145206436463649,418), (143006339466272,1), (72603235550208,1), (145275155940385,1), (145205362721824,1), (142971979727872,1), (145277303424033,49), (145274082198560,1), (145171002983424,1), (72638702584865,33), (143007446762529,33)]

private theorem packed_3_1_check_1 :
    packed_3_1_rows_1.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_2 : List (Nat × Nat) := [(72638669030432,33), (145206470018081,1), (143007413208096,1), (72637595288576,1), (145275189494817,1), (145206436463648,1), (143006339466240,1), (72603235549184,1), (145277336978465,49), (145275155940384,1), (145205362721792,1), (142971979726848,1)]

private theorem packed_3_1_check_2 :
    packed_3_1_rows_2.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_3 : List (Nat × Nat) := [(145277404087329,49), (145277303424032,49), (145274082198528,1), (145171002982400,1), (72638703633441,4), (143007447811105,2), (72638702584864,2), (145206471066657,2), (143007446762528,2), (72638669030400,2), (145277338027041,3), (145277405135905,3)]

private theorem packed_3_1_check_3 :
    packed_3_1_rows_3.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_4 : List (Nat × Nat) := [(145277336978464,3), (145277407233057,4), (145277404087328,3), (145277303424000,3), (72638703666209,4), (143007447843873,77), (72638703633440,5), (145206471099425,2), (143007447811104,2), (72638702584832,2), (145275190576161,2), (145206471066656,2)]

private theorem packed_3_1_check_4 :
    packed_3_1_rows_4.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_5 : List (Nat × Nat) := [(143007446762496,2), (72638669029376,2), (145277338059809,3), (145277405168673,3), (145277338027040,3), (145277407265825,71), (145277405135904,3), (145277336978432,3), (145277407331361,4), (145277407233056,5), (145277404087296,3), (145277303422976,3)]

private theorem packed_3_1_check_5 :
    packed_3_1_rows_5.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_6 : List (Nat × Nat) := [(72638703667233,4), (143007447844897,84), (72638703666208,5), (145206471100449,1620), (143007447843872,101), (72638703633408,6), (145275190577185,2), (145206471099424,2), (143007447811072,2), (72638702583808,2), (145277338060833,50), (145275190576160,2)]

private theorem packed_3_1_check_6 :
    packed_3_1_rows_6.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_7 : List (Nat × Nat) := [(145206471066624,2), (143007446761472,2), (72638668996608,2), (145277405169697,3), (145277338059808,3), (145277407266849,1620), (145277405168672,3), (145277338027008,3), (145277407332385,84), (145277407265824,101), (145277405135872,3), (145277336977408,3)]

private theorem packed_3_1_check_7 :
    packed_3_1_rows_7.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_8 : List (Nat × Nat) := [(145277407334433,4), (145277407331360,5), (145277407233024,6), (145277404086272,3), (145277303390208,3), (143007447844929,4), (145206471100481,84), (143007447844896,5), (145275190577217,84), (145206471100448,101), (143007447843840,6), (145277338060865,50)]

private theorem packed_3_1_check_8 :
    packed_3_1_rows_8.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_9 : List (Nat × Nat) := [(145275190577184,2), (145206471099392,2), (143007447810048,2), (145277405169729,50), (145277338060832,50), (145275190576128,2), (145206471065600,2), (143007446728704,2), (145277407266881,84), (145277405169696,3), (145277338059776,3), (145277407332417,84)]

private theorem packed_3_1_check_9 :
    packed_3_1_rows_9.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_10 : List (Nat × Nat) := [(145277407266848,101), (145277405168640,3), (145277338025984,3), (145277407334465,4), (145277407332384,5), (145277407265792,6), (145277405134848,3), (145277336944640,3), (145206471100482,4), (145275190577218,4), (145206471100480,5), (145277338060866,67)]

private theorem packed_3_1_check_10 :
    packed_3_1_rows_10.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_11 : List (Nat × Nat) := [(145275190577216,5), (145206471100416,6), (145277405169730,50), (145277338060864,50), (145275190577152,2), (145206471098368,2), (145277407266882,66), (145277405169728,50), (145277338060800,50), (145275190575104,2), (145206471032832,2), (145277407332418,4)]

private theorem packed_3_1_check_11 :
    packed_3_1_rows_11.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_12 : List (Nat × Nat) := [(145277407266880,5), (145277405169664,3), (145277338058752,3), (145277407334466,4), (145277407332416,5), (145277407266816,6), (145277405167616,3), (145277337993216,3), (144105851094049,13), (145239722460193,4), (144106924835873,13), (145240796202017,1186)]

private theorem packed_3_1_check_12 :
    packed_3_1_rows_12.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_13 : List (Nat × Nat) := [(144105851094048,13), (145276229682209,4), (145239722460192,5), (144106958390305,33), (145240829756449,1), (144106924835872,1), (145276263236641,1), (145240796202016,1), (144105851094016,1), (145277370532897,49), (145276229682208,1), (145239722460160,1)]

private theorem packed_3_1_check_13 :
    packed_3_1_rows_13.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_14 : List (Nat × Nat) := [(144106959438881,33), (145240830805025,33), (144106958390304,33), (145276264285217,1), (145240829756448,1), (144106924835840,1), (145277371581473,49), (145276263236640,1), (145240796201984,1), (144105851092992,1), (145277406184481,49), (145277370532896,49)]

private theorem packed_3_1_check_14 :
    packed_3_1_rows_14.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_15 : List (Nat × Nat) := [(145276229682176,1), (145239722459136,1), (144106959471649,13), (145240830837793,2), (144106959438880,2), (145276264317985,2), (145240830805024,2), (144106958390272,2), (145277371614241,3), (145277406217249,3), (145277371581472,3), (145277407298593,4)]

private theorem packed_3_1_check_15 :
    packed_3_1_rows_15.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_16 : List (Nat × Nat) := [(145277406184480,3), (145277370532864,3), (144106959472673,13), (145240830838817,220), (144106959471648,13), (145276264319009,2), (145240830837792,2), (144106959438848,2), (145277371615265,50), (145276264317984,2), (145240830804992,2), (144106958389248,2)]

private theorem packed_3_1_check_16 :
    packed_3_1_rows_16.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_17 : List (Nat × Nat) := [(145277406218273,3), (145277371614240,3), (145277407299617,70), (145277406217248,3), (145277371581440,3), (145277407333409,4), (145277407298592,5), (145277406184448,3), (145277370531840,3), (144106959472705,4), (145240830838849,84), (144106959472672,5)]

private theorem packed_3_1_check_17 :
    packed_3_1_rows_17.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_18 : List (Nat × Nat) := [(145276264319041,84), (145240830838816,101), (144106959471616,6), (145277371615297,50), (145276264319008,2), (145240830837760,2), (144106959437824,2), (145277406218305,50), (145277371615264,50), (145276264317952,2), (145240830803968,2), (144106958356480,2)]

private theorem packed_3_1_check_18 :
    packed_3_1_rows_18.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_19 : List (Nat × Nat) := [(145277407299649,84), (145277406218272,3), (145277371614208,3), (145277407333441,84), (145277407299616,101), (145277406217216,3), (145277371580416,3), (145277407334497,4), (145277407333408,5), (145277407298560,6), (145277406183424,3), (145277370499072,3)]

private theorem packed_3_1_check_19 :
    packed_3_1_rows_19.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_20 : List (Nat × Nat) := [(145240830838850,4), (145276264319042,4), (145240830838848,5), (145277371615298,67), (145276264319040,5), (145240830838784,6), (145277406218306,50), (145277371615296,50), (145276264318976,2), (145240830836736,2), (145277407299650,66), (145277406218304,50)]

private theorem packed_3_1_check_20 :
    packed_3_1_rows_20.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_21 : List (Nat × Nat) := [(145277371615232,50), (145276264316928,2), (145240830771200,2), (145277407333442,4), (145277407299648,5), (145277406218240,3), (145277371613184,3), (145277407334498,4), (145277407333440,5), (145277407299584,6), (145277406216192,3), (145277371547648,3)]

private theorem packed_3_1_check_21 :
    packed_3_1_rows_21.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_22 : List (Nat × Nat) := [(178190711555105,4), (180389734810657,11), (178191785296929,4), (180390808552481,2978), (178190711555104,5), (180459528029217,10), (180389734810656,11), (178191818851361,33), (180390842106913,1), (178191785296928,1), (180459561583649,1), (180390808552480,1)]

private theorem packed_3_1_check_22 :
    packed_3_1_rows_22.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_23 : List (Nat × Nat) := [(178190711555072,1), (180461709067297,49), (180459528029216,1), (180389734810624,1), (178191819899937,33), (180390843155489,33), (178191818851360,33), (180459562632225,1), (180390842106912,1), (178191785296896,1), (180461710115873,49), (180459561583648,1)]

private theorem packed_3_1_check_23 :
    packed_3_1_rows_23.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_24 : List (Nat × Nat) := [(180390808552448,1), (178190711554048,1), (180461777224737,49), (180461709067296,49), (180459528029184,1), (180389734809600,1), (178191819932705,4), (180390843188257,2), (178191819899936,2), (180459562664993,2), (180390843155488,2), (178191818851328,2)]

private theorem packed_3_1_check_24 :
    packed_3_1_rows_24.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_25 : List (Nat × Nat) := [(180461710148641,3), (180461777257505,3), (180461710115872,3), (180461779354657,7), (180461777224736,3), (180461709067264,3), (178191819933729,4), (180390843189281,76), (178191819932704,5), (180459562666017,2), (180390843188256,2), (178191819899904,2)]

private theorem packed_3_1_check_25 :
    packed_3_1_rows_25.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_26 : List (Nat × Nat) := [(180461710149665,50), (180459562664992,2), (180390843155456,2), (178191818850304,2), (180461777258529,3), (180461710148640,3), (180461779355681,118), (180461777257504,3), (180461710115840,3), (180461779421217,6), (180461779354656,7), (180461777224704,3)]

private theorem packed_3_1_check_26 :
    packed_3_1_rows_26.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_27 : List (Nat × Nat) := [(180461709066240,3), (178191819933761,4), (180390843189313,84), (178191819933728,5), (180459562666049,84), (180390843189280,101), (178191819932672,6), (180461710149697,50), (180459562666016,2), (180390843188224,2), (178191819898880,2), (180461777258561,50)]

private theorem packed_3_1_check_27 :
    packed_3_1_rows_27.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_28 : List (Nat × Nat) := [(180461710149664,50), (180459562664960,2), (180390843154432,2), (178191818817536,2), (180461779355713,84), (180461777258528,3), (180461710148608,3), (180461779421249,84), (180461779355680,101), (180461777257472,3), (180461710114816,3), (180461779423297,4)]

private theorem packed_3_1_check_28 :
    packed_3_1_rows_28.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_29 : List (Nat × Nat) := [(180461779421216,5), (180461779354624,6), (180461777223680,3), (180461709033472,3), (180390843189314,4), (180459562666050,4), (180390843189312,5), (180461710149698,67), (180459562666048,5), (180390843189248,6), (180461777258562,50), (180461710149696,50)]

private theorem packed_3_1_check_29 :
    packed_3_1_rows_29.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_30 : List (Nat × Nat) := [(180459562665984,2), (180390843187200,2), (180461779355714,66), (180461777258560,50), (180461710149632,50), (180459562663936,2), (180390843121664,2), (180461779421250,4), (180461779355712,5), (180461777258496,3), (180461710147584,3), (180461779423298,4)]

private theorem packed_3_1_check_30 :
    packed_3_1_rows_30.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_31 : List (Nat × Nat) := [(180461779421248,5), (180461779355648,6), (180461777256448,3), (180461710082048,3), (145241869943841,12), (145241903498273,146), (145276296791073,11), (145241869943840,12), (145241904546849,33), (145276297839649,1), (145241903498272,1), (145277372630049,49)]

private theorem packed_3_1_check_31 :
    packed_3_1_rows_31.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_32 : List (Nat × Nat) := [(145276296791072,1), (145241869943808,1), (145241904579617,33), (145276297872417,33), (145241904546848,33), (145277372662817,49), (145276297839648,1), (145241903498240,1), (145277406250017,49), (145277372630048,49), (145276296791040,1), (145241869942784,1)]

private theorem packed_3_1_check_32 :
    packed_3_1_rows_32.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_33 : List (Nat × Nat) := [(145241904580641,12), (145276297873441,2), (145241904579616,2), (145277372663841,50), (145276297872416,2), (145241904546816,2), (145277406251041,3), (145277372662816,3), (145277407300641,4), (145277406250016,3), (145277372630016,3), (145241904580673,12)]

private theorem packed_3_1_check_33 :
    packed_3_1_rows_33.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_34 : List (Nat × Nat) := [(145276297873473,11), (145241904580640,12), (145277372663873,50), (145276297873440,2), (145241904579584,2), (145277406251073,50), (145277372663840,50), (145276297872384,2), (145241904545792,2), (145277407300673,5), (145277406251040,3), (145277372662784,3)]

private theorem packed_3_1_check_34 :
    packed_3_1_rows_34.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_35 : List (Nat × Nat) := [(145277407333473,4), (145277407300640,5), (145277406249984,3), (145277372628992,3), (145241904580674,4), (145276297873474,4), (145241904580672,5), (145277372663874,67), (145276297873472,5), (145241904580608,6), (145277406251074,50), (145277372663872,50)]

private theorem packed_3_1_check_35 :
    packed_3_1_rows_35.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_36 : List (Nat × Nat) := [(145276297873408,2), (145241904578560,2), (145277407300674,66), (145277406251072,50), (145277372663808,50), (145276297871360,2), (145241904513024,2), (145277407333474,4), (145277407300672,5), (145277406251008,3), (145277372661760,3), (145277407334499,6)]

private theorem packed_3_1_check_36 :
    packed_3_1_rows_36.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_37 : List (Nat × Nat) := [(145277407333472,7), (145277407300608,8), (145277406248960,3), (145277372596224,3), (180425168290849,162), (180425201845281,146), (180460635325473,146), (180425168290848,162), (180425202893857,33), (180460636374049,1), (180425201845280,1), (180461743670305,49)]

private theorem packed_3_1_check_37 :
    packed_3_1_rows_37.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_38 : List (Nat × Nat) := [(180460635325472,1), (180425168290816,1), (180425202926625,33), (180460636406817,33), (180425202893856,33), (180461743703073,49), (180460636374048,1), (180425201845248,1), (180461778306081,49), (180461743670304,49), (180460635325440,1), (180425168289792,1)]

private theorem packed_3_1_check_38 :
    packed_3_1_rows_38.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_39 : List (Nat × Nat) := [(180425202927649,12), (180460636407841,2), (180425202926624,2), (180461743704097,50), (180460636406816,2), (180425202893824,2), (180461778307105,3), (180461743703072,3), (180461779388449,6), (180461778306080,3), (180461743670272,3), (180425202927681,12)]

private theorem packed_3_1_check_39 :
    packed_3_1_rows_39.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_40 : List (Nat × Nat) := [(180460636407873,11), (180425202927648,12), (180461743704129,50), (180460636407840,2), (180425202926592,2), (180461778307137,50), (180461743704096,50), (180460636406784,2), (180425202892800,2), (180461779388481,5), (180461778307104,3), (180461743703040,3)]

private theorem packed_3_1_check_40 :
    packed_3_1_rows_40.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_41 : List (Nat × Nat) := [(180461779422273,5), (180461779388448,6), (180461778306048,3), (180461743669248,3), (180425202927682,4), (180460636407874,4), (180425202927680,5), (180461743704130,67), (180460636407872,5), (180425202927616,6), (180461778307138,50), (180461743704128,50)]

private theorem packed_3_1_check_41 :
    packed_3_1_rows_41.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_42 : List (Nat × Nat) := [(180460636407808,2), (180425202925568,2), (180461779388482,66), (180461778307136,50), (180461743704064,50), (180460636405760,2), (180425202860032,2), (180461779422274,4), (180461779388480,5), (180461778307072,3), (180461743702016,3), (180461779423330,4)]

private theorem packed_3_1_check_42 :
    packed_3_1_rows_42.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_43 : List (Nat × Nat) := [(180461779422272,5), (180461779388416,6), (180461778305024,3), (180461743636480,3), (181490320180257,10), (181490353734689,9), (181559073211425,146), (181490320180256,10), (181490354783265,33), (181559074260001,1), (181490353734688,1), (181561221743649,49)]

private theorem packed_3_1_check_43 :
    packed_3_1_rows_43.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_44 : List (Nat × Nat) := [(181559073211424,1), (181490320180224,1), (181490354816033,33), (181559074292769,33), (181490354783264,33), (181561221776417,49), (181559074260000,1), (181490353734656,1), (181561288885281,49), (181561221743648,49), (181559073211392,1), (181490320179200,1)]

private theorem packed_3_1_check_44 :
    packed_3_1_rows_44.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_45 : List (Nat × Nat) := [(181490354817057,4), (181559074293793,2), (181490354816032,2), (181561221777441,50), (181559074292768,2), (181490354783232,2), (181561288886305,3), (181561221776416,3), (181561290983457,6), (181561288885280,3), (181561221743616,3), (181490354817089,4)]

private theorem packed_3_1_check_45 :
    packed_3_1_rows_45.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_46 : List (Nat × Nat) := [(181559074293825,11), (181490354817056,5), (181561221777473,50), (181559074293792,2), (181490354816000,2), (181561288886337,50), (181561221777440,50), (181559074292736,2), (181490354782208,2), (181561290983489,5), (181561288886304,3), (181561221776384,3)]

private theorem packed_3_1_check_46 :
    packed_3_1_rows_46.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_47 : List (Nat × Nat) := [(181561291049025,5), (181561290983456,6), (181561288885248,3), (181561221742592,3), (181490354817090,4), (181559074293826,4), (181490354817088,5), (181561221777474,67), (181559074293824,5), (181490354817024,6), (181561288886338,50), (181561221777472,50)]

private theorem packed_3_1_check_47 :
    packed_3_1_rows_47.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_48 : List (Nat × Nat) := [(181559074293760,2), (181490354814976,2), (181561290983490,66), (181561288886336,50), (181561221777408,50), (181559074291712,2), (181490354749440,2), (181561291049026,4), (181561290983488,5), (181561288886272,3), (181561221775360,3), (181561291051074,4)]

private theorem packed_3_1_check_48 :
    packed_3_1_rows_48.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

private def packed_3_1_rows_49 : List (Nat × Nat) := [(181561291049024,5), (181561290983424,6), (181561288884224,3), (181561221709824,3)]

private theorem packed_3_1_check_49 :
    packed_3_1_rows_49.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by decide +kernel

def packed_3_1_blocks : List (List (Nat × Nat)) := [
  packed_3_1_rows_0,
  packed_3_1_rows_1,
  packed_3_1_rows_2,
  packed_3_1_rows_3,
  packed_3_1_rows_4,
  packed_3_1_rows_5,
  packed_3_1_rows_6,
  packed_3_1_rows_7,
  packed_3_1_rows_8,
  packed_3_1_rows_9,
  packed_3_1_rows_10,
  packed_3_1_rows_11,
  packed_3_1_rows_12,
  packed_3_1_rows_13,
  packed_3_1_rows_14,
  packed_3_1_rows_15,
  packed_3_1_rows_16,
  packed_3_1_rows_17,
  packed_3_1_rows_18,
  packed_3_1_rows_19,
  packed_3_1_rows_20,
  packed_3_1_rows_21,
  packed_3_1_rows_22,
  packed_3_1_rows_23,
  packed_3_1_rows_24,
  packed_3_1_rows_25,
  packed_3_1_rows_26,
  packed_3_1_rows_27,
  packed_3_1_rows_28,
  packed_3_1_rows_29,
  packed_3_1_rows_30,
  packed_3_1_rows_31,
  packed_3_1_rows_32,
  packed_3_1_rows_33,
  packed_3_1_rows_34,
  packed_3_1_rows_35,
  packed_3_1_rows_36,
  packed_3_1_rows_37,
  packed_3_1_rows_38,
  packed_3_1_rows_39,
  packed_3_1_rows_40,
  packed_3_1_rows_41,
  packed_3_1_rows_42,
  packed_3_1_rows_43,
  packed_3_1_rows_44,
  packed_3_1_rows_45,
  packed_3_1_rows_46,
  packed_3_1_rows_47,
  packed_3_1_rows_48,
  packed_3_1_rows_49]

theorem packed_3_1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_1_blocks.flatten) :
    packedCutCheck 3 2176 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 2176 z.1 z.2) = true := by
    simp only [packed_3_1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_1_check_0
    · exact packed_3_1_check_1
    · exact packed_3_1_check_2
    · exact packed_3_1_check_3
    · exact packed_3_1_check_4
    · exact packed_3_1_check_5
    · exact packed_3_1_check_6
    · exact packed_3_1_check_7
    · exact packed_3_1_check_8
    · exact packed_3_1_check_9
    · exact packed_3_1_check_10
    · exact packed_3_1_check_11
    · exact packed_3_1_check_12
    · exact packed_3_1_check_13
    · exact packed_3_1_check_14
    · exact packed_3_1_check_15
    · exact packed_3_1_check_16
    · exact packed_3_1_check_17
    · exact packed_3_1_check_18
    · exact packed_3_1_check_19
    · exact packed_3_1_check_20
    · exact packed_3_1_check_21
    · exact packed_3_1_check_22
    · exact packed_3_1_check_23
    · exact packed_3_1_check_24
    · exact packed_3_1_check_25
    · exact packed_3_1_check_26
    · exact packed_3_1_check_27
    · exact packed_3_1_check_28
    · exact packed_3_1_check_29
    · exact packed_3_1_check_30
    · exact packed_3_1_check_31
    · exact packed_3_1_check_32
    · exact packed_3_1_check_33
    · exact packed_3_1_check_34
    · exact packed_3_1_check_35
    · exact packed_3_1_check_36
    · exact packed_3_1_check_37
    · exact packed_3_1_check_38
    · exact packed_3_1_check_39
    · exact packed_3_1_check_40
    · exact packed_3_1_check_41
    · exact packed_3_1_check_42
    · exact packed_3_1_check_43
    · exact packed_3_1_check_44
    · exact packed_3_1_check_45
    · exact packed_3_1_check_46
    · exact packed_3_1_check_47
    · exact packed_3_1_check_48
    · exact packed_3_1_check_49
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_1_checked
end Erdos151.Order67.RankTwelveSupport
