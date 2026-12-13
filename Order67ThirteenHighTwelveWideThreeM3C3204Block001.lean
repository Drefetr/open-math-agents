import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block1 : List (Nat × Nat) := [(36319317196800,4), (72637595254784,4), (72638703665152,4), (107787573002240,4), (107821967376384,4), (108922585219072,4), (108922587348992,4), (108957986193408,65), (108958054350848,66), (141872468066304,4), (143005231087616,4), (143007412125696,4), (144105851060224,4), (144106959470592,4), (144142358315008,4), (144142424342528,4), (144142426472448,4), (145171001901056,4), (145206471032832,4), (145238614081536,4), (145240795119616,4), (145275189493760,4), (145276264251392,4), (145277370531840,4), (145277372661760,4)]
private theorem wide_three_floor_m3_c3204_block1_row0 : floorReplayComputation 3 3 3204 36319317196800 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row1 : floorReplayComputation 3 3 3204 72637595254784 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row2 : floorReplayComputation 3 3 3204 72638703665152 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row3 : floorReplayComputation 3 3 3204 107787573002240 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row4 : floorReplayComputation 3 3 3204 107821967376384 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row5 : floorReplayComputation 3 3 3204 108922585219072 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row6 : floorReplayComputation 3 3 3204 108922587348992 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row7 : floorReplayComputation 3 3 3204 108957986193408 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row8 : floorReplayComputation 3 3 3204 108958054350848 66 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row9 : floorReplayComputation 3 3 3204 141872468066304 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row10 : floorReplayComputation 3 3 3204 143005231087616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row11 : floorReplayComputation 3 3 3204 143007412125696 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row12 : floorReplayComputation 3 3 3204 144105851060224 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row13 : floorReplayComputation 3 3 3204 144106959470592 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row14 : floorReplayComputation 3 3 3204 144142358315008 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row15 : floorReplayComputation 3 3 3204 144142424342528 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row16 : floorReplayComputation 3 3 3204 144142426472448 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row17 : floorReplayComputation 3 3 3204 145171001901056 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row18 : floorReplayComputation 3 3 3204 145206471032832 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row19 : floorReplayComputation 3 3 3204 145238614081536 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row20 : floorReplayComputation 3 3 3204 145240795119616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row21 : floorReplayComputation 3 3 3204 145275189493760 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row22 : floorReplayComputation 3 3 3204 145276264251392 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row23 : floorReplayComputation 3 3 3204 145277370531840 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block1_row24 : floorReplayComputation 3 3 3204 145277372661760 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block1_checked : wide_three_floor_m3_c3204_block1.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block1, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block1_row0, wide_three_floor_m3_c3204_block1_row1, wide_three_floor_m3_c3204_block1_row2, wide_three_floor_m3_c3204_block1_row3, wide_three_floor_m3_c3204_block1_row4, wide_three_floor_m3_c3204_block1_row5, wide_three_floor_m3_c3204_block1_row6, wide_three_floor_m3_c3204_block1_row7, wide_three_floor_m3_c3204_block1_row8, wide_three_floor_m3_c3204_block1_row9, wide_three_floor_m3_c3204_block1_row10, wide_three_floor_m3_c3204_block1_row11, wide_three_floor_m3_c3204_block1_row12, wide_three_floor_m3_c3204_block1_row13, wide_three_floor_m3_c3204_block1_row14, wide_three_floor_m3_c3204_block1_row15, wide_three_floor_m3_c3204_block1_row16, wide_three_floor_m3_c3204_block1_row17, wide_three_floor_m3_c3204_block1_row18, wide_three_floor_m3_c3204_block1_row19, wide_three_floor_m3_c3204_block1_row20, wide_three_floor_m3_c3204_block1_row21, wide_three_floor_m3_c3204_block1_row22, wide_three_floor_m3_c3204_block1_row23, wide_three_floor_m3_c3204_block1_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block1_checked

end Erdos151.Order67.RankTwelveSupport
