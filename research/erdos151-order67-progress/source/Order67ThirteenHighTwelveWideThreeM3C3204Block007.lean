import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block7 : List (Nat × Nat) := [(36319351832576,4), (71502615543808,4), (72603235516416,4), (107787607638016,4), (107823006482432,4), (107823074639872,4), (108955837661184,4), (108958018699264,4), (108958020829184,66), (140737488355328,4), (142970871349248,4), (143007446761472,4), (144071491321856,4), (144141284540416,4), (144142392950784,4), (145204254343168,4), (145206435381248,4), (145240829755392,4), (145241904513024,4), (145274047561728,4), (145276228599808,4), (145276296757248,4), (145276298887168,4), (145277405167616,4), (145277407297536,4)]
private theorem wide_three_floor_m3_c3204_block7_row0 : floorReplayComputation 3 3 3204 36319351832576 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row1 : floorReplayComputation 3 3 3204 71502615543808 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row2 : floorReplayComputation 3 3 3204 72603235516416 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row3 : floorReplayComputation 3 3 3204 107787607638016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row4 : floorReplayComputation 3 3 3204 107823006482432 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row5 : floorReplayComputation 3 3 3204 107823074639872 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row6 : floorReplayComputation 3 3 3204 108955837661184 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row7 : floorReplayComputation 3 3 3204 108958018699264 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row8 : floorReplayComputation 3 3 3204 108958020829184 66 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row9 : floorReplayComputation 3 3 3204 140737488355328 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row10 : floorReplayComputation 3 3 3204 142970871349248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row11 : floorReplayComputation 3 3 3204 143007446761472 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row12 : floorReplayComputation 3 3 3204 144071491321856 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row13 : floorReplayComputation 3 3 3204 144141284540416 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row14 : floorReplayComputation 3 3 3204 144142392950784 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row15 : floorReplayComputation 3 3 3204 145204254343168 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row16 : floorReplayComputation 3 3 3204 145206435381248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row17 : floorReplayComputation 3 3 3204 145240829755392 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row18 : floorReplayComputation 3 3 3204 145241904513024 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row19 : floorReplayComputation 3 3 3204 145274047561728 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row20 : floorReplayComputation 3 3 3204 145276228599808 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row21 : floorReplayComputation 3 3 3204 145276296757248 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row22 : floorReplayComputation 3 3 3204 145276298887168 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row23 : floorReplayComputation 3 3 3204 145277405167616 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block7_row24 : floorReplayComputation 3 3 3204 145277407297536 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block7_checked : wide_three_floor_m3_c3204_block7.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block7, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block7_row0, wide_three_floor_m3_c3204_block7_row1, wide_three_floor_m3_c3204_block7_row2, wide_three_floor_m3_c3204_block7_row3, wide_three_floor_m3_c3204_block7_row4, wide_three_floor_m3_c3204_block7_row5, wide_three_floor_m3_c3204_block7_row6, wide_three_floor_m3_c3204_block7_row7, wide_three_floor_m3_c3204_block7_row8, wide_three_floor_m3_c3204_block7_row9, wide_three_floor_m3_c3204_block7_row10, wide_three_floor_m3_c3204_block7_row11, wide_three_floor_m3_c3204_block7_row12, wide_three_floor_m3_c3204_block7_row13, wide_three_floor_m3_c3204_block7_row14, wide_three_floor_m3_c3204_block7_row15, wide_three_floor_m3_c3204_block7_row16, wide_three_floor_m3_c3204_block7_row17, wide_three_floor_m3_c3204_block7_row18, wide_three_floor_m3_c3204_block7_row19, wide_three_floor_m3_c3204_block7_row20, wide_three_floor_m3_c3204_block7_row21, wide_three_floor_m3_c3204_block7_row22, wide_three_floor_m3_c3204_block7_row23, wide_three_floor_m3_c3204_block7_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block7_checked

end Erdos151.Order67.RankTwelveSupport
