import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part0 : List (Nat × Nat) := [
  (36319351833632, 4),
  (106688096011296, 4),
  (108887119266848, 4),
  (108955838743584, 4),
  (108957986227232, 4),
  (108958053336096, 4),
  (108958055433248, 4),
  (108958055498784, 66),
  (108958055500832, 66),
  (108958055500896, 5989),
  (177056840188960, 4),
  (179255863444512, 4),
  (179324582921248, 4),
  (179326730404896, 4),
  (179326797513760, 4),
  (179326799610912, 4)]

private theorem light_eleven_three_m1_c0_u0_part0_row_0 : elevenReplayComputation 1 3 0 0 36319351833632 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_1 : elevenReplayComputation 1 3 0 0 106688096011296 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_2 : elevenReplayComputation 1 3 0 0 108887119266848 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_3 : elevenReplayComputation 1 3 0 0 108955838743584 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_4 : elevenReplayComputation 1 3 0 0 108957986227232 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_5 : elevenReplayComputation 1 3 0 0 108958053336096 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_6 : elevenReplayComputation 1 3 0 0 108958055433248 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_7 : elevenReplayComputation 1 3 0 0 108958055498784 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_8 : elevenReplayComputation 1 3 0 0 108958055500832 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_9 : elevenReplayComputation 1 3 0 0 108958055500896 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_10 : elevenReplayComputation 1 3 0 0 177056840188960 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_11 : elevenReplayComputation 1 3 0 0 179255863444512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_12 : elevenReplayComputation 1 3 0 0 179324582921248 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_13 : elevenReplayComputation 1 3 0 0 179326730404896 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_14 : elevenReplayComputation 1 3 0 0 179326797513760 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part0_row_15 : elevenReplayComputation 1 3 0 0 179326799610912 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part0_checked : light_eleven_three_m1_c0_u0_part0.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part0,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part0_row_0,light_eleven_three_m1_c0_u0_part0_row_1,light_eleven_three_m1_c0_u0_part0_row_2,light_eleven_three_m1_c0_u0_part0_row_3,light_eleven_three_m1_c0_u0_part0_row_4,light_eleven_three_m1_c0_u0_part0_row_5,light_eleven_three_m1_c0_u0_part0_row_6,light_eleven_three_m1_c0_u0_part0_row_7,light_eleven_three_m1_c0_u0_part0_row_8,light_eleven_three_m1_c0_u0_part0_row_9,light_eleven_three_m1_c0_u0_part0_row_10,light_eleven_three_m1_c0_u0_part0_row_11,light_eleven_three_m1_c0_u0_part0_row_12,light_eleven_three_m1_c0_u0_part0_row_13,light_eleven_three_m1_c0_u0_part0_row_14,light_eleven_three_m1_c0_u0_part0_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part0_checked
end Erdos151.Order67.RankTwelveSupport
