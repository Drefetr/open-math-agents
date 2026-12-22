import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_3_0_2_block_0 : List (Nat × Nat) := [(145277407330304,4), (180461779419136,65), (215646151507968,66), (250830523596800,1057), (181561291046912,65), (216745663135744,4), (251930035224576,65), (217845174763520,66), (253029546852352,66), (254129058480128,1057)]
theorem marked_3_0_2_block_0_replay : marked_3_0_2_block_0.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_1 : List (Nat × Nat) := [(181595650785280,65), (216780022874112,65), (251964394962944,65), (217879534501888,66), (253063906590720,1057), (254163418218496,1057), (217913894240256,66), (253098266329088,66), (254197777956864,1057), (254232137695232,1057)]
theorem marked_3_0_2_block_1_replay : marked_3_0_2_block_1.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_2 : List (Nat × Nat) := [(181596724527104,4), (216781096615936,65), (251965468704768,4), (217880608243712,1057), (253064980332544,1057), (254164491960320,66), (217914967982080,66), (253099340070912,1057), (254198851698688,1057), (254233211437056,66)]
theorem marked_3_0_2_block_2_replay : marked_3_0_2_block_2.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_3 : List (Nat × Nat) := [(217916041723904,4), (253100413812736,4), (254199925440512,65), (254234285178880,65), (254235358920704,1057), (181596758081536,65), (216781130170368,4), (251965502259200,65), (217880641798144,66), (253065013886976,66)]
theorem marked_3_0_2_block_3_replay : marked_3_0_2_block_3.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_4 : List (Nat × Nat) := [(254164525514752,1057), (217915001536512,65), (253099373625344,1057), (254198885253120,66), (254233244991488,1057), (217916075278336,4), (253100447367168,65), (254199958994944,65), (254234318733312,4), (254235392475136,1057)]
theorem marked_3_0_2_block_4_replay : marked_3_0_2_block_4.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_5 : List (Nat × Nat) := [(217916108832768,66), (253100480921600,66), (254199992549376,1057), (254234352287744,1057), (254235426029568,1057), (254235459584000,1057), (181596759130112,4), (216781131218944,65), (251965503307776,4), (217880642846720,66)]
theorem marked_3_0_2_block_5_replay : marked_3_0_2_block_5.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_6 : List (Nat × Nat) := [(253065014935552,1057), (254164526563328,66), (217915002585088,4), (253099374673920,66), (254198886301696,1057), (254233246040064,66), (217916076326912,65), (253100448415744,65), (254199960043520,4), (254234319781888,65)]
theorem marked_3_0_2_block_6_replay : marked_3_0_2_block_6.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_7 : List (Nat × Nat) := [(254235393523712,1057), (217916109881344,66), (253100481970176,1057), (254199993597952,1057), (254234353336320,66), (254235427078144,1057), (254235460632576,1057), (217916110929920,4), (253100483018752,4), (254199994646528,65)]
theorem marked_3_0_2_block_7_replay : marked_3_0_2_block_7.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_8 : List (Nat × Nat) := [(254234354384896,65), (254235428126720,1057), (254235461681152,1057), (254235462729728,801), (181596759162880,4), (216781131251712,4), (251965503340544,4), (217880642879488,66), (253065014968320,66), (254164526596096,66)]
theorem marked_3_0_2_block_8_replay : marked_3_0_2_block_8.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_9 : List (Nat × Nat) := [(217915002617856,4), (253099374706688,1057), (254198886334464,66), (254233246072832,66), (217916076359680,4), (253100448448512,4), (254199960076288,65), (254234319814656,4), (254235393556480,66), (217916109914112,1057)]
theorem marked_3_0_2_block_9_replay : marked_3_0_2_block_9.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_10 : List (Nat × Nat) := [(253100482002944,1057), (254199993630720,66), (254234353369088,1057), (254235427110912,1057), (254235460665344,66), (217916110962688,4), (253100483051520,65), (254199994679296,65), (254234354417664,4), (254235428159488,1057)]
theorem marked_3_0_2_block_10_replay : marked_3_0_2_block_10.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_2_block_11 : List (Nat × Nat) := [(254235461713920,1057), (254235462762496,801), (217916110995456,4), (253100483084288,4), (254199994712064,65), (254234354450432,65), (254235428192256,65), (254235461746688,65), (254235462795264,801), (254235462828032,801)]
theorem marked_3_0_2_block_11_replay : marked_3_0_2_block_11.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 2 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
