import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block12 : List (Nat × Nat) := [(36319351799808,4), (71503723921408,4), (106686987632640,4), (107787607605248,4), (108920370626560,4), (108922551664640,4), (108956946038784,4), (108958020796416,65), (142971979726848,4), (143007378571264,4), (143007446728704,4), (144140209750016,4), (144142390788096,4), (144142392918016,4), (145170968346624,4), (145205362720768,4), (145240761565184,4), (145240829722624,4), (145241938132992,4), (145275155939328,4), (145276298854400,4), (145277336977408,4), (145277403004928,4), (145277405134848,4), (145277407264768,4)]
private theorem wide_three_floor_m3_c3204_block12_row0 : floorReplayComputation 3 3 3204 36319351799808 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row1 : floorReplayComputation 3 3 3204 71503723921408 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row2 : floorReplayComputation 3 3 3204 106686987632640 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row3 : floorReplayComputation 3 3 3204 107787607605248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row4 : floorReplayComputation 3 3 3204 108920370626560 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row5 : floorReplayComputation 3 3 3204 108922551664640 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row6 : floorReplayComputation 3 3 3204 108956946038784 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row7 : floorReplayComputation 3 3 3204 108958020796416 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row8 : floorReplayComputation 3 3 3204 142971979726848 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row9 : floorReplayComputation 3 3 3204 143007378571264 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row10 : floorReplayComputation 3 3 3204 143007446728704 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row11 : floorReplayComputation 3 3 3204 144140209750016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row12 : floorReplayComputation 3 3 3204 144142390788096 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row13 : floorReplayComputation 3 3 3204 144142392918016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row14 : floorReplayComputation 3 3 3204 145170968346624 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row15 : floorReplayComputation 3 3 3204 145205362720768 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row16 : floorReplayComputation 3 3 3204 145240761565184 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row17 : floorReplayComputation 3 3 3204 145240829722624 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row18 : floorReplayComputation 3 3 3204 145241938132992 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row19 : floorReplayComputation 3 3 3204 145275155939328 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row20 : floorReplayComputation 3 3 3204 145276298854400 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row21 : floorReplayComputation 3 3 3204 145277336977408 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row22 : floorReplayComputation 3 3 3204 145277403004928 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row23 : floorReplayComputation 3 3 3204 145277405134848 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block12_row24 : floorReplayComputation 3 3 3204 145277407264768 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block12_checked : wide_three_floor_m3_c3204_block12.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block12, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block12_row0, wide_three_floor_m3_c3204_block12_row1, wide_three_floor_m3_c3204_block12_row2, wide_three_floor_m3_c3204_block12_row3, wide_three_floor_m3_c3204_block12_row4, wide_three_floor_m3_c3204_block12_row5, wide_three_floor_m3_c3204_block12_row6, wide_three_floor_m3_c3204_block12_row7, wide_three_floor_m3_c3204_block12_row8, wide_three_floor_m3_c3204_block12_row9, wide_three_floor_m3_c3204_block12_row10, wide_three_floor_m3_c3204_block12_row11, wide_three_floor_m3_c3204_block12_row12, wide_three_floor_m3_c3204_block12_row13, wide_three_floor_m3_c3204_block12_row14, wide_three_floor_m3_c3204_block12_row15, wide_three_floor_m3_c3204_block12_row16, wide_three_floor_m3_c3204_block12_row17, wide_three_floor_m3_c3204_block12_row18, wide_three_floor_m3_c3204_block12_row19, wide_three_floor_m3_c3204_block12_row20, wide_three_floor_m3_c3204_block12_row21, wide_three_floor_m3_c3204_block12_row22, wide_three_floor_m3_c3204_block12_row23, wide_three_floor_m3_c3204_block12_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block12_checked

end Erdos151.Order67.RankTwelveSupport
