import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block2 : List (Nat × Nat) := [(36318243454976,4), (72603235549184,4), (72638634393600,4), (72638702551040,4), (105553116266496,4), (107786499260416,4), (107823074672640,4), (108887119233024,4), (108956912451584,4), (108958020861952,65), (143006338383872,4), (144071491354624,4), (144106890199040,4), (144106958356480,4), (144141284573184,4), (144142427488256,4), (145239721377792,4), (145241902415872,4), (145241904545792,4), (145275190509568,4), (145276296790016,4), (145276298919936,4), (145277303390208,4), (145277371547648,4), (145277407330304,4)]
private theorem wide_three_floor_m3_c3204_block2_row0 : floorReplayComputation 3 3 3204 36318243454976 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row1 : floorReplayComputation 3 3 3204 72603235549184 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row2 : floorReplayComputation 3 3 3204 72638634393600 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row3 : floorReplayComputation 3 3 3204 72638702551040 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row4 : floorReplayComputation 3 3 3204 105553116266496 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row5 : floorReplayComputation 3 3 3204 107786499260416 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row6 : floorReplayComputation 3 3 3204 107823074672640 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row7 : floorReplayComputation 3 3 3204 108887119233024 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row8 : floorReplayComputation 3 3 3204 108956912451584 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row9 : floorReplayComputation 3 3 3204 108958020861952 65 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row10 : floorReplayComputation 3 3 3204 143006338383872 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row11 : floorReplayComputation 3 3 3204 144071491354624 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row12 : floorReplayComputation 3 3 3204 144106890199040 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row13 : floorReplayComputation 3 3 3204 144106958356480 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row14 : floorReplayComputation 3 3 3204 144141284573184 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row15 : floorReplayComputation 3 3 3204 144142427488256 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row16 : floorReplayComputation 3 3 3204 145239721377792 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row17 : floorReplayComputation 3 3 3204 145241902415872 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row18 : floorReplayComputation 3 3 3204 145241904545792 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row19 : floorReplayComputation 3 3 3204 145275190509568 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row20 : floorReplayComputation 3 3 3204 145276296790016 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row21 : floorReplayComputation 3 3 3204 145276298919936 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row22 : floorReplayComputation 3 3 3204 145277303390208 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row23 : floorReplayComputation 3 3 3204 145277371547648 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block2_row24 : floorReplayComputation 3 3 3204 145277407330304 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block2_checked : wide_three_floor_m3_c3204_block2.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block2, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block2_row0, wide_three_floor_m3_c3204_block2_row1, wide_three_floor_m3_c3204_block2_row2, wide_three_floor_m3_c3204_block2_row3, wide_three_floor_m3_c3204_block2_row4, wide_three_floor_m3_c3204_block2_row5, wide_three_floor_m3_c3204_block2_row6, wide_three_floor_m3_c3204_block2_row7, wide_three_floor_m3_c3204_block2_row8, wide_three_floor_m3_c3204_block2_row9, wide_three_floor_m3_c3204_block2_row10, wide_three_floor_m3_c3204_block2_row11, wide_three_floor_m3_c3204_block2_row12, wide_three_floor_m3_c3204_block2_row13, wide_three_floor_m3_c3204_block2_row14, wide_three_floor_m3_c3204_block2_row15, wide_three_floor_m3_c3204_block2_row16, wide_three_floor_m3_c3204_block2_row17, wide_three_floor_m3_c3204_block2_row18, wide_three_floor_m3_c3204_block2_row19, wide_three_floor_m3_c3204_block2_row20, wide_three_floor_m3_c3204_block2_row21, wide_three_floor_m3_c3204_block2_row22, wide_three_floor_m3_c3204_block2_row23, wide_three_floor_m3_c3204_block2_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block2_checked

end Erdos151.Order67.RankTwelveSupport
