import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_3_0_0_block_0 : List (Nat × Nat) := [(36319351832576,4), (106688096010240,66), (177056840187904,67), (247425584365568,1074), (108887119265792,66), (179255863443456,4), (249624607621120,66), (181454886699008,67), (251823630876672,67), (254022654132224,1074)]
theorem marked_3_0_0_block_0_replay : marked_3_0_0_block_0.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_1 : List (Nat × Nat) := [(108955838742528,66), (179324582920192,66), (249693327097856,66), (181523606175744,67), (251892350353408,1074), (254091373608960,1074), (181592325652480,67), (251961069830144,67), (254160093085696,1074), (254228812562432,1074)]
theorem marked_3_0_0_block_1_replay : marked_3_0_0_block_1.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_2 : List (Nat × Nat) := [(108957986226176,4), (179326730403840,66), (249695474581504,4), (181525753659392,1074), (251894497837056,1074), (254093521092608,67), (181594473136128,67), (251963217313792,1074), (254162240569344,1074), (254230960046080,67)]
theorem marked_3_0_0_block_2_replay : marked_3_0_0_block_2.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_3 : List (Nat × Nat) := [(181596620619776,4), (251965364797440,4), (254164388052992,66), (254233107529728,66), (254235255013376,1074), (108958053335040,66), (179326797512704,4), (249695541690368,66), (181525820768256,67), (251894564945920,67)]
theorem marked_3_0_0_block_3_replay : marked_3_0_0_block_3.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_4 : List (Nat × Nat) := [(254093588201472,1074), (181594540244992,66), (251963284422656,1074), (254162307678208,67), (254231027154944,1074), (181596687728640,4), (251965431906304,66), (254164455161856,66), (254233174638592,4), (254235322122240,1074)]
theorem marked_3_0_0_block_4_replay : marked_3_0_0_block_4.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_5 : List (Nat × Nat) := [(181596754837504,67), (251965499015168,67), (254164522270720,1074), (254233241747456,1074), (254235389231104,1074), (254235456339968,1074), (108958055432192,4), (179326799609856,66), (249695543787520,4), (181525822865408,67)]
theorem marked_3_0_0_block_5_replay : marked_3_0_0_block_5.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_6 : List (Nat × Nat) := [(251894567043072,1074), (254093590298624,67), (181594542342144,4), (251963286519808,67), (254162309775360,1074), (254231029252096,67), (181596689825792,66), (251965434003456,66), (254164457259008,4), (254233176735744,66)]
theorem marked_3_0_0_block_6_replay : marked_3_0_0_block_6.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_7 : List (Nat × Nat) := [(254235324219392,1074), (181596756934656,67), (251965501112320,1074), (254164524367872,1074), (254233243844608,67), (254235391328256,1074), (254235458437120,1074), (181596759031808,4), (251965503209472,4), (254164526465024,66)]
theorem marked_3_0_0_block_7_replay : marked_3_0_0_block_7.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_8 : List (Nat × Nat) := [(254233245941760,66), (254235393425408,1074), (254235460534272,1074), (254235462631424,1), (108958055497728,4), (179326799675392,4), (249695543853056,4), (181525822930944,67), (251894567108608,67), (254093590364160,67)]
theorem marked_3_0_0_block_8_replay : marked_3_0_0_block_8.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_9 : List (Nat × Nat) := [(181594542407680,4), (251963286585344,1074), (254162309840896,67), (254231029317632,67), (181596689891328,4), (251965434068992,4), (254164457324544,66), (254233176801280,4), (254235324284928,67), (181596757000192,1074)]
theorem marked_3_0_0_block_9_replay : marked_3_0_0_block_9.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_10 : List (Nat × Nat) := [(251965501177856,1074), (254164524433408,67), (254233243910144,1074), (254235391393792,1074), (254235458502656,67), (181596759097344,4), (251965503275008,66), (254164526530560,66), (254233246007296,4), (254235393490944,1074)]
theorem marked_3_0_0_block_10_replay : marked_3_0_0_block_10.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_0_block_11 : List (Nat × Nat) := [(254235460599808,1074), (254235462696960,1), (181596759162880,4), (251965503340544,4), (254164526596096,66), (254233246072832,66), (254235393556480,66), (254235460665344,66), (254235462762496,1), (254235462828032,1)]
theorem marked_3_0_0_block_11_replay : marked_3_0_0_block_11.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 0 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
