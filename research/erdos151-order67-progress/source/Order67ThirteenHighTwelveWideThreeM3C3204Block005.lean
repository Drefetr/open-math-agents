import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block5 : List (Nat × Nat) := [(35184372088832,4), (72637594206208,4), (106652627894272,4), (107823041085440,4), (108886010888192,4), (108922586300416,4), (108955804106752,4), (108957985144832,4), (108958053302272,65), (108958055432192,16690), (141872467017728,4), (143007413207040,4), (144105850011648,4), (144141319143424,4), (144142425423872,65), (144142427553792,66), (145171002982400,4), (145206401826816,4), (145206469984256,4), (145240796200960,4), (145241939116032,4), (145274082164736,4), (145275190575104,4), (145276195045376,4), (145276263202816,4), (145277371613184,4)]
private theorem wide_three_floor_m3_c3204_block5_row0 : floorReplayComputation 3 3 3204 35184372088832 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row1 : floorReplayComputation 3 3 3204 72637594206208 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row2 : floorReplayComputation 3 3 3204 106652627894272 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row3 : floorReplayComputation 3 3 3204 107823041085440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row4 : floorReplayComputation 3 3 3204 108886010888192 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row5 : floorReplayComputation 3 3 3204 108922586300416 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row6 : floorReplayComputation 3 3 3204 108955804106752 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row7 : floorReplayComputation 3 3 3204 108957985144832 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row8 : floorReplayComputation 3 3 3204 108958053302272 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row9 : floorReplayComputation 3 3 3204 108958055432192 16690 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row10 : floorReplayComputation 3 3 3204 141872467017728 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row11 : floorReplayComputation 3 3 3204 143007413207040 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row12 : floorReplayComputation 3 3 3204 144105850011648 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row13 : floorReplayComputation 3 3 3204 144141319143424 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row14 : floorReplayComputation 3 3 3204 144142425423872 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row15 : floorReplayComputation 3 3 3204 144142427553792 66 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row16 : floorReplayComputation 3 3 3204 145171002982400 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row17 : floorReplayComputation 3 3 3204 145206401826816 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row18 : floorReplayComputation 3 3 3204 145206469984256 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row19 : floorReplayComputation 3 3 3204 145240796200960 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row20 : floorReplayComputation 3 3 3204 145241939116032 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row21 : floorReplayComputation 3 3 3204 145274082164736 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row22 : floorReplayComputation 3 3 3204 145275190575104 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row23 : floorReplayComputation 3 3 3204 145276195045376 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row24 : floorReplayComputation 3 3 3204 145276263202816 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block5_row25 : floorReplayComputation 3 3 3204 145277371613184 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block5_checked : wide_three_floor_m3_c3204_block5.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block5, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block5_row0, wide_three_floor_m3_c3204_block5_row1, wide_three_floor_m3_c3204_block5_row2, wide_three_floor_m3_c3204_block5_row3, wide_three_floor_m3_c3204_block5_row4, wide_three_floor_m3_c3204_block5_row5, wide_three_floor_m3_c3204_block5_row6, wide_three_floor_m3_c3204_block5_row7, wide_three_floor_m3_c3204_block5_row8, wide_three_floor_m3_c3204_block5_row9, wide_three_floor_m3_c3204_block5_row10, wide_three_floor_m3_c3204_block5_row11, wide_three_floor_m3_c3204_block5_row12, wide_three_floor_m3_c3204_block5_row13, wide_three_floor_m3_c3204_block5_row14, wide_three_floor_m3_c3204_block5_row15, wide_three_floor_m3_c3204_block5_row16, wide_three_floor_m3_c3204_block5_row17, wide_three_floor_m3_c3204_block5_row18, wide_three_floor_m3_c3204_block5_row19, wide_three_floor_m3_c3204_block5_row20, wide_three_floor_m3_c3204_block5_row21, wide_three_floor_m3_c3204_block5_row22, wide_three_floor_m3_c3204_block5_row23, wide_three_floor_m3_c3204_block5_row24, wide_three_floor_m3_c3204_block5_row25, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block5_checked

end Erdos151.Order67.RankTwelveSupport
