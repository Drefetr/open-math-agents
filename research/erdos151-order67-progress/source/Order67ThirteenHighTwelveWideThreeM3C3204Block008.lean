import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block8 : List (Nat × Nat) := [(36283883716608,4), (71503722840064,4), (72638669029376,4), (107752139522048,4), (107821932740608,4), (108922552713216,4), (108956944957440,4), (108956947087360,65), (108958055497728,279654865011), (142971978645504,4), (143007447777280,4), (144106924834816,4), (144140210798592,4), (144141319208960,4), (144142323679232,4), (144142391836672,4), (145205361639424,4), (145240830771200,4), (145241937051648,4), (145241939181568,4), (145272973819904,4), (145275154857984,4), (145277335896064,4), (145277338025984,4), (145277404053504,4), (145277406183424,4)]
private theorem wide_three_floor_m3_c3204_block8_row0 : floorReplayComputation 3 3 3204 36283883716608 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row1 : floorReplayComputation 3 3 3204 71503722840064 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row2 : floorReplayComputation 3 3 3204 72638669029376 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row3 : floorReplayComputation 3 3 3204 107752139522048 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row4 : floorReplayComputation 3 3 3204 107821932740608 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row5 : floorReplayComputation 3 3 3204 108922552713216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row6 : floorReplayComputation 3 3 3204 108956944957440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row7 : floorReplayComputation 3 3 3204 108956947087360 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row8 : floorReplayComputation 3 3 3204 108958055497728 279654865011 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row9 : floorReplayComputation 3 3 3204 142971978645504 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row10 : floorReplayComputation 3 3 3204 143007447777280 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row11 : floorReplayComputation 3 3 3204 144106924834816 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row12 : floorReplayComputation 3 3 3204 144140210798592 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row13 : floorReplayComputation 3 3 3204 144141319208960 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row14 : floorReplayComputation 3 3 3204 144142323679232 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row15 : floorReplayComputation 3 3 3204 144142391836672 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row16 : floorReplayComputation 3 3 3204 145205361639424 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row17 : floorReplayComputation 3 3 3204 145240830771200 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row18 : floorReplayComputation 3 3 3204 145241937051648 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row19 : floorReplayComputation 3 3 3204 145241939181568 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row20 : floorReplayComputation 3 3 3204 145272973819904 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row21 : floorReplayComputation 3 3 3204 145275154857984 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row22 : floorReplayComputation 3 3 3204 145277335896064 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row23 : floorReplayComputation 3 3 3204 145277338025984 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row24 : floorReplayComputation 3 3 3204 145277404053504 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block8_row25 : floorReplayComputation 3 3 3204 145277406183424 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block8_checked : wide_three_floor_m3_c3204_block8.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block8, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block8_row0, wide_three_floor_m3_c3204_block8_row1, wide_three_floor_m3_c3204_block8_row2, wide_three_floor_m3_c3204_block8_row3, wide_three_floor_m3_c3204_block8_row4, wide_three_floor_m3_c3204_block8_row5, wide_three_floor_m3_c3204_block8_row6, wide_three_floor_m3_c3204_block8_row7, wide_three_floor_m3_c3204_block8_row8, wide_three_floor_m3_c3204_block8_row9, wide_three_floor_m3_c3204_block8_row10, wide_three_floor_m3_c3204_block8_row11, wide_three_floor_m3_c3204_block8_row12, wide_three_floor_m3_c3204_block8_row13, wide_three_floor_m3_c3204_block8_row14, wide_three_floor_m3_c3204_block8_row15, wide_three_floor_m3_c3204_block8_row16, wide_three_floor_m3_c3204_block8_row17, wide_three_floor_m3_c3204_block8_row18, wide_three_floor_m3_c3204_block8_row19, wide_three_floor_m3_c3204_block8_row20, wide_three_floor_m3_c3204_block8_row21, wide_three_floor_m3_c3204_block8_row22, wide_three_floor_m3_c3204_block8_row23, wide_three_floor_m3_c3204_block8_row24, wide_three_floor_m3_c3204_block8_row25, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block8_checked

end Erdos151.Order67.RankTwelveSupport
