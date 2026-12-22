import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block6 : List (Nat × Nat) := [(71503689285632,4), (72638701502464,4), (72638703632384,4), (107821967343616,4), (107823075753984,4), (108887118184448,4), (108922587316224,4), (108954730364928,4), (108956911403008,4), (142971945091072,4), (143006339465216,4), (144106957307904,4), (144106959437824,4), (144142358282240,4), (144142426439680,4), (145135534866432,4), (145205328084992,4), (145239722459136,4), (145241903497216,4), (145275121303552,4), (145275189460992,4), (145276297871360,4), (145277302341632,4), (145277370499072,4), (145277372628992,4)]
private theorem wide_three_floor_m3_c3204_block6_row0 : floorReplayComputation 3 3 3204 71503689285632 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row1 : floorReplayComputation 3 3 3204 72638701502464 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row2 : floorReplayComputation 3 3 3204 72638703632384 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row3 : floorReplayComputation 3 3 3204 107821967343616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row4 : floorReplayComputation 3 3 3204 107823075753984 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row5 : floorReplayComputation 3 3 3204 108887118184448 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row6 : floorReplayComputation 3 3 3204 108922587316224 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row7 : floorReplayComputation 3 3 3204 108954730364928 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row8 : floorReplayComputation 3 3 3204 108956911403008 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row9 : floorReplayComputation 3 3 3204 142971945091072 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row10 : floorReplayComputation 3 3 3204 143006339465216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row11 : floorReplayComputation 3 3 3204 144106957307904 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row12 : floorReplayComputation 3 3 3204 144106959437824 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row13 : floorReplayComputation 3 3 3204 144142358282240 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row14 : floorReplayComputation 3 3 3204 144142426439680 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row15 : floorReplayComputation 3 3 3204 145135534866432 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row16 : floorReplayComputation 3 3 3204 145205328084992 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row17 : floorReplayComputation 3 3 3204 145239722459136 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row18 : floorReplayComputation 3 3 3204 145241903497216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row19 : floorReplayComputation 3 3 3204 145275121303552 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row20 : floorReplayComputation 3 3 3204 145275189460992 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row21 : floorReplayComputation 3 3 3204 145276297871360 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row22 : floorReplayComputation 3 3 3204 145277302341632 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row23 : floorReplayComputation 3 3 3204 145277370499072 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block6_row24 : floorReplayComputation 3 3 3204 145277372628992 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block6_checked : wide_three_floor_m3_c3204_block6.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block6, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block6_row0, wide_three_floor_m3_c3204_block6_row1, wide_three_floor_m3_c3204_block6_row2, wide_three_floor_m3_c3204_block6_row3, wide_three_floor_m3_c3204_block6_row4, wide_three_floor_m3_c3204_block6_row5, wide_three_floor_m3_c3204_block6_row6, wide_three_floor_m3_c3204_block6_row7, wide_three_floor_m3_c3204_block6_row8, wide_three_floor_m3_c3204_block6_row9, wide_three_floor_m3_c3204_block6_row10, wide_three_floor_m3_c3204_block6_row11, wide_three_floor_m3_c3204_block6_row12, wide_three_floor_m3_c3204_block6_row13, wide_three_floor_m3_c3204_block6_row14, wide_three_floor_m3_c3204_block6_row15, wide_three_floor_m3_c3204_block6_row16, wide_three_floor_m3_c3204_block6_row17, wide_three_floor_m3_c3204_block6_row18, wide_three_floor_m3_c3204_block6_row19, wide_three_floor_m3_c3204_block6_row20, wide_three_floor_m3_c3204_block6_row21, wide_three_floor_m3_c3204_block6_row22, wide_three_floor_m3_c3204_block6_row23, wide_three_floor_m3_c3204_block6_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block6_checked

end Erdos151.Order67.RankTwelveSupport
