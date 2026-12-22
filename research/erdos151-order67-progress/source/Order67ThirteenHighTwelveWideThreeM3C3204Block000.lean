import Order67ThirteenHighTwelveFloorReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wide_three_floor_m3_c3204_block0 : List (Nat × Nat) := [(0,4), (71468255805440,4), (72638668996608,4), (106688094928896,4), (107823041118208,4), (108921477922816,4), (108956947054592,4), (108958053335040,1043), (108958055464960,1102747697), (142936511610880,4), (143006304829440,4), (144106924802048,4), (144141317046272,4), (144141319176192,4), (144142427586560,1057), (145169894604800,4), (145206470017024,4), (145239687823360,4), (145241868861440,4), (145241937018880,4), (145241939148800,4), (145274082197504,4), (145276263235584,4), (145277337993216,4), (145277406150656,4)]
private theorem wide_three_floor_m3_c3204_block0_row0 : floorReplayComputation 3 3 3204 0 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row1 : floorReplayComputation 3 3 3204 71468255805440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row2 : floorReplayComputation 3 3 3204 72638668996608 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row3 : floorReplayComputation 3 3 3204 106688094928896 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row4 : floorReplayComputation 3 3 3204 107823041118208 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row5 : floorReplayComputation 3 3 3204 108921477922816 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row6 : floorReplayComputation 3 3 3204 108956947054592 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row7 : floorReplayComputation 3 3 3204 108958053335040 1043 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row8 : floorReplayComputation 3 3 3204 108958055464960 1102747697 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row9 : floorReplayComputation 3 3 3204 142936511610880 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row10 : floorReplayComputation 3 3 3204 143006304829440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row11 : floorReplayComputation 3 3 3204 144106924802048 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row12 : floorReplayComputation 3 3 3204 144141317046272 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row13 : floorReplayComputation 3 3 3204 144141319176192 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row14 : floorReplayComputation 3 3 3204 144142427586560 1057 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row15 : floorReplayComputation 3 3 3204 145169894604800 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row16 : floorReplayComputation 3 3 3204 145206470017024 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row17 : floorReplayComputation 3 3 3204 145239687823360 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row18 : floorReplayComputation 3 3 3204 145241868861440 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row19 : floorReplayComputation 3 3 3204 145241937018880 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row20 : floorReplayComputation 3 3 3204 145241939148800 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row21 : floorReplayComputation 3 3 3204 145274082197504 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row22 : floorReplayComputation 3 3 3204 145276263235584 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row23 : floorReplayComputation 3 3 3204 145277337993216 4 = true := by decide +kernel
private theorem wide_three_floor_m3_c3204_block0_row24 : floorReplayComputation 3 3 3204 145277406150656 4 = true := by decide +kernel
theorem wide_three_floor_m3_c3204_block0_checked : wide_three_floor_m3_c3204_block0.all (fun z => floorReplayComputation 3 3 3204 z.1 z.2) = true := by
  simp only [wide_three_floor_m3_c3204_block0, List.all_cons, List.all_nil, wide_three_floor_m3_c3204_block0_row0, wide_three_floor_m3_c3204_block0_row1, wide_three_floor_m3_c3204_block0_row2, wide_three_floor_m3_c3204_block0_row3, wide_three_floor_m3_c3204_block0_row4, wide_three_floor_m3_c3204_block0_row5, wide_three_floor_m3_c3204_block0_row6, wide_three_floor_m3_c3204_block0_row7, wide_three_floor_m3_c3204_block0_row8, wide_three_floor_m3_c3204_block0_row9, wide_three_floor_m3_c3204_block0_row10, wide_three_floor_m3_c3204_block0_row11, wide_three_floor_m3_c3204_block0_row12, wide_three_floor_m3_c3204_block0_row13, wide_three_floor_m3_c3204_block0_row14, wide_three_floor_m3_c3204_block0_row15, wide_three_floor_m3_c3204_block0_row16, wide_three_floor_m3_c3204_block0_row17, wide_three_floor_m3_c3204_block0_row18, wide_three_floor_m3_c3204_block0_row19, wide_three_floor_m3_c3204_block0_row20, wide_three_floor_m3_c3204_block0_row21, wide_three_floor_m3_c3204_block0_row22, wide_three_floor_m3_c3204_block0_row23, wide_three_floor_m3_c3204_block0_row24, Bool.true_and]
#print axioms wide_three_floor_m3_c3204_block0_checked

end Erdos151.Order67.RankTwelveSupport
