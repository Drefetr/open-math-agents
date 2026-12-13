import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block4 : List (Nat × Nat) := [(71503723888640,4), (72636486909952,4), (72638667948032,4), (106688096010240,4), (108887084630016,4), (108921479004160,4), (108956877848576,4), (108956946006016,4), (108958054416384,16787), (141871359721472,4), (142971979694080,4), (144104742715392,4), (144106923753472,4), (144141318127616,4), (144142392885248,4), (145205362688000,4), (145206471098368,4), (145241869942784,4), (145241935970304,4), (145241938100224,4), (145275155906560,4), (145276264316928,4), (145277268787200,4), (145277336944640,4), (145277405102080,4), (145277407232000,4)]
private theorem wide_three_floor_m3_c3204_block4_row0 : floorReplayComputation 3 3 3204 71503723888640 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row1 : floorReplayComputation 3 3 3204 72636486909952 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row2 : floorReplayComputation 3 3 3204 72638667948032 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row3 : floorReplayComputation 3 3 3204 106688096010240 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row4 : floorReplayComputation 3 3 3204 108887084630016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row5 : floorReplayComputation 3 3 3204 108921479004160 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row6 : floorReplayComputation 3 3 3204 108956877848576 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row7 : floorReplayComputation 3 3 3204 108956946006016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row8 : floorReplayComputation 3 3 3204 108958054416384 16787 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row9 : floorReplayComputation 3 3 3204 141871359721472 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row10 : floorReplayComputation 3 3 3204 142971979694080 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row11 : floorReplayComputation 3 3 3204 144104742715392 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row12 : floorReplayComputation 3 3 3204 144106923753472 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row13 : floorReplayComputation 3 3 3204 144141318127616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row14 : floorReplayComputation 3 3 3204 144142392885248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row15 : floorReplayComputation 3 3 3204 145205362688000 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row16 : floorReplayComputation 3 3 3204 145206471098368 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row17 : floorReplayComputation 3 3 3204 145241869942784 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row18 : floorReplayComputation 3 3 3204 145241935970304 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row19 : floorReplayComputation 3 3 3204 145241938100224 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row20 : floorReplayComputation 3 3 3204 145275155906560 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row21 : floorReplayComputation 3 3 3204 145276264316928 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row22 : floorReplayComputation 3 3 3204 145277268787200 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row23 : floorReplayComputation 3 3 3204 145277336944640 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row24 : floorReplayComputation 3 3 3204 145277405102080 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block4_row25 : floorReplayComputation 3 3 3204 145277407232000 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block4_checked : wide_three_floor_m3_c3204_block4.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block4, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block4_row0, wide_three_floor_m3_c3204_block4_row1, wide_three_floor_m3_c3204_block4_row2, wide_three_floor_m3_c3204_block4_row3, wide_three_floor_m3_c3204_block4_row4, wide_three_floor_m3_c3204_block4_row5, wide_three_floor_m3_c3204_block4_row6, wide_three_floor_m3_c3204_block4_row7, wide_three_floor_m3_c3204_block4_row8, wide_three_floor_m3_c3204_block4_row9, wide_three_floor_m3_c3204_block4_row10, wide_three_floor_m3_c3204_block4_row11, wide_three_floor_m3_c3204_block4_row12, wide_three_floor_m3_c3204_block4_row13, wide_three_floor_m3_c3204_block4_row14, wide_three_floor_m3_c3204_block4_row15, wide_three_floor_m3_c3204_block4_row16, wide_three_floor_m3_c3204_block4_row17, wide_three_floor_m3_c3204_block4_row18, wide_three_floor_m3_c3204_block4_row19, wide_three_floor_m3_c3204_block4_row20, wide_three_floor_m3_c3204_block4_row21, wide_three_floor_m3_c3204_block4_row22, wide_three_floor_m3_c3204_block4_row23, wide_three_floor_m3_c3204_block4_row24, wide_three_floor_m3_c3204_block4_row25, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block4_checked

end Erdos151.Order67.RankTwelveSupport
