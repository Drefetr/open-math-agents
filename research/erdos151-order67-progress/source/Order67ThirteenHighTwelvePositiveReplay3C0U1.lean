import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_3_0_1_block_0 : List (Nat × Nat) := [(72638703665152,4), (107823075753984,65), (213376192020480,67), (248560564109312,1073), (108922587381760,65), (214475703648256,4), (249660075737088,65), (217774238531584,67), (252958610620416,67), (254058122248192,1073)]
theorem marked_3_0_1_block_0_replay : marked_3_0_1_block_0.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_1 : List (Nat × Nat) := [(108956947120128,65), (214510063386624,65), (249694435475456,65), (217808598269952,67), (252992970358784,1073), (254092481986560,1073), (217911677485056,67), (253096049573888,67), (254195561201664,1073), (254229920940032,1073)]
theorem marked_3_0_1_block_1_replay : marked_3_0_1_block_1.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_2 : List (Nat × Nat) := [(108958020861952,4), (214511137128448,65), (249695509217280,4), (217809672011776,1073), (252994044100608,1073), (254093555728384,67), (217912751226880,67), (253097123315712,1073), (254196634943488,1073), (254230994681856,67)]
theorem marked_3_0_1_block_2_replay : marked_3_0_1_block_2.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_3 : List (Nat × Nat) := [(217915972452352,4), (253100344541184,4), (254199856168960,65), (254234215907328,65), (254235289649152,1073), (108958054416384,65), (214511170682880,4), (249695542771712,65), (217809705566208,67), (252994077655040,67)]
theorem marked_3_0_1_block_3_replay : marked_3_0_1_block_3.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_4 : List (Nat × Nat) := [(254093589282816,1073), (217912784781312,65), (253097156870144,1073), (254196668497920,67), (254231028236288,1073), (217916006006784,4), (253100378095616,65), (254199889723392,65), (254234249461760,4), (254235323203584,1073)]
theorem marked_3_0_1_block_4_replay : marked_3_0_1_block_4.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_5 : List (Nat × Nat) := [(217916106670080,67), (253100478758912,67), (254199990386688,1073), (254234350125056,1073), (254235423866880,1073), (254235457421312,1073), (108958055464960,4), (214511171731456,65), (249695543820288,4), (217809706614784,67)]
theorem marked_3_0_1_block_5_replay : marked_3_0_1_block_5.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_6 : List (Nat × Nat) := [(252994078703616,1073), (254093590331392,67), (217912785829888,4), (253097157918720,67), (254196669546496,1073), (254231029284864,67), (217916007055360,65), (253100379144192,65), (254199890771968,4), (254234250510336,65)]
theorem marked_3_0_1_block_6_replay : marked_3_0_1_block_6.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_7 : List (Nat × Nat) := [(254235324252160,1073), (217916107718656,67), (253100479807488,1073), (254199991435264,1073), (254234351173632,67), (254235424915456,1073), (254235458469888,1073), (217916110864384,4), (253100482953216,4), (254199994580992,65)]
theorem marked_3_0_1_block_7_replay : marked_3_0_1_block_7.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_8 : List (Nat × Nat) := [(254234354319360,65), (254235428061184,1073), (254235461615616,1073), (254235462664192,33), (108958055497728,4), (214511171764224,4), (249695543853056,4), (217809706647552,67), (252994078736384,67), (254093590364160,67)]
theorem marked_3_0_1_block_8_replay : marked_3_0_1_block_8.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_9 : List (Nat × Nat) := [(217912785862656,4), (253097157951488,1073), (254196669579264,67), (254231029317632,67), (217916007088128,4), (253100379176960,4), (254199890804736,65), (254234250543104,4), (254235324284928,67), (217916107751424,1073)]
theorem marked_3_0_1_block_9_replay : marked_3_0_1_block_9.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_10 : List (Nat × Nat) := [(253100479840256,1073), (254199991468032,67), (254234351206400,1073), (254235424948224,1073), (254235458502656,67), (217916110897152,4), (253100482985984,65), (254199994613760,65), (254234354352128,4), (254235428093952,1073)]
theorem marked_3_0_1_block_10_replay : marked_3_0_1_block_10.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

def marked_3_0_1_block_11 : List (Nat × Nat) := [(254235461648384,1073), (254235462696960,33), (217916110995456,4), (253100483084288,4), (254199994712064,65), (254234354450432,65), (254235428192256,65), (254235461746688,65), (254235462795264,33), (254235462828032,33)]
theorem marked_3_0_1_block_11_replay : marked_3_0_1_block_11.all (fun z => positiveTraceRejected (packedCutRows 3 0 z.1) (7 <<< 3) 1 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
