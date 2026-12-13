import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block9 : List (Nat × Nat) := [(72603200913408,4), (72637595287552,4), (106688095977472,4), (107820858998784,4), (107823040036864,4), (108921478971392,4), (108922587381760,4), (108957986226176,66), (108958052253696,4), (108958054383616,1057), (141872468099072,4), (144071456718848,4), (144105851092992,4), (144141249937408,4), (144141318094848,4), (144142426505216,65), (145206468935680,4), (145206471065600,4), (145241869910016,4), (145241938067456,4), (145274081116160,4), (145276262154240,4), (145276264284160,4), (145277372694528,4), (145277407199232,4)]
private theorem wide_three_floor_m3_c3204_block9_row0 : floorReplayComputation 3 3 3204 72603200913408 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row1 : floorReplayComputation 3 3 3204 72637595287552 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row2 : floorReplayComputation 3 3 3204 106688095977472 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row3 : floorReplayComputation 3 3 3204 107820858998784 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row4 : floorReplayComputation 3 3 3204 107823040036864 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row5 : floorReplayComputation 3 3 3204 108921478971392 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row6 : floorReplayComputation 3 3 3204 108922587381760 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row7 : floorReplayComputation 3 3 3204 108957986226176 66 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row8 : floorReplayComputation 3 3 3204 108958052253696 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row9 : floorReplayComputation 3 3 3204 108958054383616 1057 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row10 : floorReplayComputation 3 3 3204 141872468099072 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row11 : floorReplayComputation 3 3 3204 144071456718848 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row12 : floorReplayComputation 3 3 3204 144105851092992 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row13 : floorReplayComputation 3 3 3204 144141249937408 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row14 : floorReplayComputation 3 3 3204 144141318094848 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row15 : floorReplayComputation 3 3 3204 144142426505216 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row16 : floorReplayComputation 3 3 3204 145206468935680 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row17 : floorReplayComputation 3 3 3204 145206471065600 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row18 : floorReplayComputation 3 3 3204 145241869910016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row19 : floorReplayComputation 3 3 3204 145241938067456 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row20 : floorReplayComputation 3 3 3204 145274081116160 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row21 : floorReplayComputation 3 3 3204 145276262154240 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row22 : floorReplayComputation 3 3 3204 145276264284160 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row23 : floorReplayComputation 3 3 3204 145277372694528 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block9_row24 : floorReplayComputation 3 3 3204 145277407199232 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block9_checked : wide_three_floor_m3_c3204_block9.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block9, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block9_row0, wide_three_floor_m3_c3204_block9_row1, wide_three_floor_m3_c3204_block9_row2, wide_three_floor_m3_c3204_block9_row3, wide_three_floor_m3_c3204_block9_row4, wide_three_floor_m3_c3204_block9_row5, wide_three_floor_m3_c3204_block9_row6, wide_three_floor_m3_c3204_block9_row7, wide_three_floor_m3_c3204_block9_row8, wide_three_floor_m3_c3204_block9_row9, wide_three_floor_m3_c3204_block9_row10, wide_three_floor_m3_c3204_block9_row11, wide_three_floor_m3_c3204_block9_row12, wide_three_floor_m3_c3204_block9_row13, wide_three_floor_m3_c3204_block9_row14, wide_three_floor_m3_c3204_block9_row15, wide_three_floor_m3_c3204_block9_row16, wide_three_floor_m3_c3204_block9_row17, wide_three_floor_m3_c3204_block9_row18, wide_three_floor_m3_c3204_block9_row19, wide_three_floor_m3_c3204_block9_row20, wide_three_floor_m3_c3204_block9_row21, wide_three_floor_m3_c3204_block9_row22, wide_three_floor_m3_c3204_block9_row23, wide_three_floor_m3_c3204_block9_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block9_checked

end Erdos151.Order67.RankTwelveSupport
