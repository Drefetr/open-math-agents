import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block11 : List (Nat × Nat) := [(72603234467840,4), (72638703599616,4), (106688061374464,4), (107823073591296,4), (107823075721216,4), (108851651149824,4), (108921444368384,4), (108955838742528,4), (108958019780608,65), (143006339432448,4), (143007447842816,4), (144071490273280,4), (144106959405056,4), (144139102453760,4), (144141283491840,4), (145206436462592,4), (145239722426368,4), (145240830836736,4), (145241835307008,4), (145241903464448,4), (145276229681152,4), (145276295708672,4), (145276297838592,4), (145277372596224,4), (145277406248960,4)]
private theorem wide_three_floor_m3_c3204_block11_row0 : floorReplayComputation 3 3 3204 72603234467840 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row1 : floorReplayComputation 3 3 3204 72638703599616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row2 : floorReplayComputation 3 3 3204 106688061374464 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row3 : floorReplayComputation 3 3 3204 107823073591296 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row4 : floorReplayComputation 3 3 3204 107823075721216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row5 : floorReplayComputation 3 3 3204 108851651149824 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row6 : floorReplayComputation 3 3 3204 108921444368384 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row7 : floorReplayComputation 3 3 3204 108955838742528 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row8 : floorReplayComputation 3 3 3204 108958019780608 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row9 : floorReplayComputation 3 3 3204 143006339432448 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row10 : floorReplayComputation 3 3 3204 143007447842816 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row11 : floorReplayComputation 3 3 3204 144071490273280 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row12 : floorReplayComputation 3 3 3204 144106959405056 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row13 : floorReplayComputation 3 3 3204 144139102453760 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row14 : floorReplayComputation 3 3 3204 144141283491840 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row15 : floorReplayComputation 3 3 3204 145206436462592 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row16 : floorReplayComputation 3 3 3204 145239722426368 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row17 : floorReplayComputation 3 3 3204 145240830836736 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row18 : floorReplayComputation 3 3 3204 145241835307008 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row19 : floorReplayComputation 3 3 3204 145241903464448 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row20 : floorReplayComputation 3 3 3204 145276229681152 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row21 : floorReplayComputation 3 3 3204 145276295708672 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row22 : floorReplayComputation 3 3 3204 145276297838592 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row23 : floorReplayComputation 3 3 3204 145277372596224 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block11_row24 : floorReplayComputation 3 3 3204 145277406248960 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block11_checked : wide_three_floor_m3_c3204_block11.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block11, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block11_row0, wide_three_floor_m3_c3204_block11_row1, wide_three_floor_m3_c3204_block11_row2, wide_three_floor_m3_c3204_block11_row3, wide_three_floor_m3_c3204_block11_row4, wide_three_floor_m3_c3204_block11_row5, wide_three_floor_m3_c3204_block11_row6, wide_three_floor_m3_c3204_block11_row7, wide_three_floor_m3_c3204_block11_row8, wide_three_floor_m3_c3204_block11_row9, wide_three_floor_m3_c3204_block11_row10, wide_three_floor_m3_c3204_block11_row11, wide_three_floor_m3_c3204_block11_row12, wide_three_floor_m3_c3204_block11_row13, wide_three_floor_m3_c3204_block11_row14, wide_three_floor_m3_c3204_block11_row15, wide_three_floor_m3_c3204_block11_row16, wide_three_floor_m3_c3204_block11_row17, wide_three_floor_m3_c3204_block11_row18, wide_three_floor_m3_c3204_block11_row19, wide_three_floor_m3_c3204_block11_row20, wide_three_floor_m3_c3204_block11_row21, wide_three_floor_m3_c3204_block11_row22, wide_three_floor_m3_c3204_block11_row23, wide_three_floor_m3_c3204_block11_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block11_checked

end Erdos151.Order67.RankTwelveSupport
