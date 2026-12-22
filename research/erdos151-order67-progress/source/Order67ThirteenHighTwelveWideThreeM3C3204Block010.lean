import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block10 : List (Nat × Nat) := [(70368744177664,4), (72602127171584,4), (72638702583808,4), (107821966295040,4), (108887119265792,4), (108922518110208,4), (108922586267648,4), (108956912484352,65), (108958055399424,1057), (141836999983104,4), (143007413174272,4), (144070382977024,4), (144106958389248,4), (144140176195584,4), (144142357233664,4), (144142425391104,4), (144142427521024,65), (145171002949632,4), (145240796168192,4), (145241904578560,4), (145275188412416,4), (145275190542336,4), (145276298952704,4), (145277303422976,4), (145277369450496,4), (145277371580416,4)]
private theorem wide_three_floor_m3_c3204_block10_row0 : floorReplayComputation 3 3 3204 70368744177664 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row1 : floorReplayComputation 3 3 3204 72602127171584 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row2 : floorReplayComputation 3 3 3204 72638702583808 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row3 : floorReplayComputation 3 3 3204 107821966295040 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row4 : floorReplayComputation 3 3 3204 108887119265792 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row5 : floorReplayComputation 3 3 3204 108922518110208 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row6 : floorReplayComputation 3 3 3204 108922586267648 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row7 : floorReplayComputation 3 3 3204 108956912484352 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row8 : floorReplayComputation 3 3 3204 108958055399424 1057 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row9 : floorReplayComputation 3 3 3204 141836999983104 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row10 : floorReplayComputation 3 3 3204 143007413174272 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row11 : floorReplayComputation 3 3 3204 144070382977024 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row12 : floorReplayComputation 3 3 3204 144106958389248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row13 : floorReplayComputation 3 3 3204 144140176195584 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row14 : floorReplayComputation 3 3 3204 144142357233664 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row15 : floorReplayComputation 3 3 3204 144142425391104 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row16 : floorReplayComputation 3 3 3204 144142427521024 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row17 : floorReplayComputation 3 3 3204 145171002949632 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row18 : floorReplayComputation 3 3 3204 145240796168192 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row19 : floorReplayComputation 3 3 3204 145241904578560 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row20 : floorReplayComputation 3 3 3204 145275188412416 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row21 : floorReplayComputation 3 3 3204 145275190542336 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row22 : floorReplayComputation 3 3 3204 145276298952704 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row23 : floorReplayComputation 3 3 3204 145277303422976 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row24 : floorReplayComputation 3 3 3204 145277369450496 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block10_row25 : floorReplayComputation 3 3 3204 145277371580416 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block10_checked : wide_three_floor_m3_c3204_block10.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block10, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block10_row0, wide_three_floor_m3_c3204_block10_row1, wide_three_floor_m3_c3204_block10_row2, wide_three_floor_m3_c3204_block10_row3, wide_three_floor_m3_c3204_block10_row4, wide_three_floor_m3_c3204_block10_row5, wide_three_floor_m3_c3204_block10_row6, wide_three_floor_m3_c3204_block10_row7, wide_three_floor_m3_c3204_block10_row8, wide_three_floor_m3_c3204_block10_row9, wide_three_floor_m3_c3204_block10_row10, wide_three_floor_m3_c3204_block10_row11, wide_three_floor_m3_c3204_block10_row12, wide_three_floor_m3_c3204_block10_row13, wide_three_floor_m3_c3204_block10_row14, wide_three_floor_m3_c3204_block10_row15, wide_three_floor_m3_c3204_block10_row16, wide_three_floor_m3_c3204_block10_row17, wide_three_floor_m3_c3204_block10_row18, wide_three_floor_m3_c3204_block10_row19, wide_three_floor_m3_c3204_block10_row20, wide_three_floor_m3_c3204_block10_row21, wide_three_floor_m3_c3204_block10_row22, wide_three_floor_m3_c3204_block10_row23, wide_three_floor_m3_c3204_block10_row24, wide_three_floor_m3_c3204_block10_row25, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block10_checked

end Erdos151.Order67.RankTwelveSupport
