import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part4 : List (Nat × Nat) := [
  (251823630877728, 4),
  (251892350354464, 4),
  (251894497838112, 4),
  (251894564946976, 4),
  (251894567044128, 4),
  (251894567109664, 4),
  (251894567111712, 66),
  (251894567111776, 5989),
  (251961069831200, 4),
  (251963217314848, 4),
  (251963284423712, 4),
  (251963286520864, 4),
  (251963286586400, 4),
  (251963286588448, 4),
  (251963286588512, 66),
  (251965364798496, 4)]

private theorem light_eleven_three_m1_c0_u0_part4_row_0 : elevenReplayComputation 1 3 0 0 251823630877728 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_1 : elevenReplayComputation 1 3 0 0 251892350354464 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_2 : elevenReplayComputation 1 3 0 0 251894497838112 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_3 : elevenReplayComputation 1 3 0 0 251894564946976 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_4 : elevenReplayComputation 1 3 0 0 251894567044128 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_5 : elevenReplayComputation 1 3 0 0 251894567109664 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_6 : elevenReplayComputation 1 3 0 0 251894567111712 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_7 : elevenReplayComputation 1 3 0 0 251894567111776 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_8 : elevenReplayComputation 1 3 0 0 251961069831200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_9 : elevenReplayComputation 1 3 0 0 251963217314848 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_10 : elevenReplayComputation 1 3 0 0 251963284423712 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_11 : elevenReplayComputation 1 3 0 0 251963286520864 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_12 : elevenReplayComputation 1 3 0 0 251963286586400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_13 : elevenReplayComputation 1 3 0 0 251963286588448 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_14 : elevenReplayComputation 1 3 0 0 251963286588512 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part4_row_15 : elevenReplayComputation 1 3 0 0 251965364798496 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part4_checked : light_eleven_three_m1_c0_u0_part4.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part4,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part4_row_0,light_eleven_three_m1_c0_u0_part4_row_1,light_eleven_three_m1_c0_u0_part4_row_2,light_eleven_three_m1_c0_u0_part4_row_3,light_eleven_three_m1_c0_u0_part4_row_4,light_eleven_three_m1_c0_u0_part4_row_5,light_eleven_three_m1_c0_u0_part4_row_6,light_eleven_three_m1_c0_u0_part4_row_7,light_eleven_three_m1_c0_u0_part4_row_8,light_eleven_three_m1_c0_u0_part4_row_9,light_eleven_three_m1_c0_u0_part4_row_10,light_eleven_three_m1_c0_u0_part4_row_11,light_eleven_three_m1_c0_u0_part4_row_12,light_eleven_three_m1_c0_u0_part4_row_13,light_eleven_three_m1_c0_u0_part4_row_14,light_eleven_three_m1_c0_u0_part4_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part4_checked
end Erdos151.Order67.RankTwelveSupport
