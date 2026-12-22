import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block3 : List (Nat × Nat) := [(36319350751232,4), (72567767433216,4), (72637560651776,4), (107787606556672,4), (107823075688448,4), (108922552745984,4), (108955838709760,4), (108956947120128,4), (108957951590400,4), (108958019747840,4), (141872433463296,4), (143007445680128,4), (143007447810048,4), (144036023238656,4), (144105816457216,4), (144140210831360,4), (144142391869440,4), (145206436429824,4), (145240828674048,4), (145240830803968,4), (145241939214336,4), (145276229648384,4), (145276297805824,4), (145277338058752,4), (145277404086272,4), (145277406216192,4)]
private theorem wide_three_floor_m3_c3204_block3_row0 : floorReplayComputation 3 3 3204 36319350751232 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row1 : floorReplayComputation 3 3 3204 72567767433216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row2 : floorReplayComputation 3 3 3204 72637560651776 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row3 : floorReplayComputation 3 3 3204 107787606556672 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row4 : floorReplayComputation 3 3 3204 107823075688448 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row5 : floorReplayComputation 3 3 3204 108922552745984 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row6 : floorReplayComputation 3 3 3204 108955838709760 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row7 : floorReplayComputation 3 3 3204 108956947120128 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row8 : floorReplayComputation 3 3 3204 108957951590400 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row9 : floorReplayComputation 3 3 3204 108958019747840 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row10 : floorReplayComputation 3 3 3204 141872433463296 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row11 : floorReplayComputation 3 3 3204 143007445680128 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row12 : floorReplayComputation 3 3 3204 143007447810048 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row13 : floorReplayComputation 3 3 3204 144036023238656 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row14 : floorReplayComputation 3 3 3204 144105816457216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row15 : floorReplayComputation 3 3 3204 144140210831360 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row16 : floorReplayComputation 3 3 3204 144142391869440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row17 : floorReplayComputation 3 3 3204 145206436429824 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row18 : floorReplayComputation 3 3 3204 145240828674048 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row19 : floorReplayComputation 3 3 3204 145240830803968 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row20 : floorReplayComputation 3 3 3204 145241939214336 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row21 : floorReplayComputation 3 3 3204 145276229648384 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row22 : floorReplayComputation 3 3 3204 145276297805824 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row23 : floorReplayComputation 3 3 3204 145277338058752 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row24 : floorReplayComputation 3 3 3204 145277404086272 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block3_row25 : floorReplayComputation 3 3 3204 145277406216192 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block3_checked : wide_three_floor_m3_c3204_block3.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block3, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block3_row0, wide_three_floor_m3_c3204_block3_row1, wide_three_floor_m3_c3204_block3_row2, wide_three_floor_m3_c3204_block3_row3, wide_three_floor_m3_c3204_block3_row4, wide_three_floor_m3_c3204_block3_row5, wide_three_floor_m3_c3204_block3_row6, wide_three_floor_m3_c3204_block3_row7, wide_three_floor_m3_c3204_block3_row8, wide_three_floor_m3_c3204_block3_row9, wide_three_floor_m3_c3204_block3_row10, wide_three_floor_m3_c3204_block3_row11, wide_three_floor_m3_c3204_block3_row12, wide_three_floor_m3_c3204_block3_row13, wide_three_floor_m3_c3204_block3_row14, wide_three_floor_m3_c3204_block3_row15, wide_three_floor_m3_c3204_block3_row16, wide_three_floor_m3_c3204_block3_row17, wide_three_floor_m3_c3204_block3_row18, wide_three_floor_m3_c3204_block3_row19, wide_three_floor_m3_c3204_block3_row20, wide_three_floor_m3_c3204_block3_row21, wide_three_floor_m3_c3204_block3_row22, wide_three_floor_m3_c3204_block3_row23, wide_three_floor_m3_c3204_block3_row24, wide_three_floor_m3_c3204_block3_row25, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block3_checked

end Erdos151.Order67.RankTwelveSupport
