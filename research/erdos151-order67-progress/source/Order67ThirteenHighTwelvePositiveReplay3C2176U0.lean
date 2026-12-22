import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_3_2176_0_block_0 : List (Nat × Nat) := [(36319351832576,4), (106688096010240,66), (177056840187904,67), (108887119265792,66), (179255863443456,1074), (181454886699008,67), (108955838742528,4), (179324582920192,1074), (181523606175744,1074), (181592325652480,4)]
theorem marked_3_2176_0_block_0_replay : marked_3_2176_0_block_0.all (fun z => positiveTraceRejected (packedCutRows 3 2176 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_2176_0_block_1 : List (Nat × Nat) := [(108957986226176,66), (179326730403840,67), (181525753659392,1074), (181594473136128,66), (181596620619776,67), (108958053335040,4), (179326797512704,1074), (181525820768256,67), (181594540244992,66), (181596687728640,1074)]
theorem marked_3_2176_0_block_1_replay : marked_3_2176_0_block_1.all (fun z => positiveTraceRejected (packedCutRows 3 2176 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_2176_0_block_2 : List (Nat × Nat) := [(181596754837504,4), (108958055432192,4), (179326799609856,67), (181525822865408,1074), (181594542342144,4), (181596689825792,67), (181596756934656,66), (181596759031808,4), (108958055497728,4), (179326799675392,67)]
theorem marked_3_2176_0_block_2_replay : marked_3_2176_0_block_2.all (fun z => positiveTraceRejected (packedCutRows 3 2176 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_2176_0_block_3 : List (Nat × Nat) := [(181525822930944,4), (181594542407680,66), (181596689891328,67), (181596757000192,4), (181596759097344,66), (181596759162880,4)]
theorem marked_3_2176_0_block_3_replay : marked_3_2176_0_block_3.all (fun z => positiveTraceRejected (packedCutRows 3 2176 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
