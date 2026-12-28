import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case102 : Point := ⟨⟨true,true⟩,⟨5,5⟩,3⟩
def refs102 : List ℕ := [
  17,35,57,58,59,98,99,100,101,102,104,105,106,107,108,109,110,111,114,115,
  116,119,120,121,123,125,126,128,129,130,131,133,134,135,138,139,141,142,146,233,
  235,270,339,340,341,344,345,346,347,349,350,351,353,354,355,356,358,359,363,366,
  367,368,369,370,371,372,373,375,376,377,378,379,380,381,382,383,388,393,420,434,
  436,438,439,440,442,443,444,445,446,448,449,450,451,452,453,454,459,461,462,469]
def trees102 : List Tree := [
  .leaf ⟨19,19,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨48,48,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .four 5 (.fork .eight 0 (.leaf ⟨69,69,0⟩) (.fork .four 4 (.fork .one 2 (.leaf ⟨28,28,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 4 (.fork .one 3 (.leaf ⟨39,39,0⟩) (.fork .five 2 (.fork .four 3 (.fork .five 1 (.fork .one 4 (.leaf ⟨27,27,0⟩) (.fork .four 2 (.fork .three 2 (.leaf ⟨79,79,0⟩) (.fork .one 5 (.leaf ⟨27,27,0⟩) (.leaf ⟨80,80,0⟩))) (.leaf ⟨81,49,37⟩))) (.fork .four 2 (.leaf ⟨50,50,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.leaf ⟨51,51,0⟩)))) (.leaf ⟨82,82,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨51,51,0⟩)) (.fork .one 3 (.leaf ⟨28,28,0⟩) (.fork .three 4 (.fork .four 3 (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 2 (.leaf ⟨52,52,0⟩) (.fork .four 2 (.leaf ⟨74,74,0⟩) (.fork .two 3 (.leaf ⟨83,83,0⟩) (.leaf ⟨20,20,0⟩)))) (.leaf ⟨75,75,0⟩)) (.leaf ⟨75,75,0⟩)) (.leaf ⟨74,74,0⟩)) (.leaf ⟨20,20,0⟩)) (.leaf ⟨1,1,0⟩)))) (.leaf ⟨1,1,0⟩))) (.leaf ⟨90,90,0⟩))) (.leaf ⟨90,90,0⟩)) (.fork .three 4 (.fork .one 3 (.leaf ⟨28,28,0⟩) (.fork .five 3 (.fork .three 2 (.leaf ⟨53,53,0⟩) (.fork .eight 0 (.leaf ⟨69,69,0⟩) (.fork .seven 2 (.fork .two 5 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .one 4 (.leaf ⟨99,99,0⟩) (.fork .two 4 (.fork .six 2 (.fork .five 2 (.fork .nine 0 (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨28,28,0⟩) (.leaf ⟨36,36,0⟩)) (.leaf ⟨54,54,0⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨28,28,0⟩) (.leaf ⟨36,36,0⟩)) (.leaf ⟨54,54,0⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨28,28,0⟩) (.leaf ⟨36,36,0⟩)) (.leaf ⟨54,54,0⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))))) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩)) (.leaf ⟨53,53,0⟩))) (.leaf ⟨89,89,0⟩)) (.leaf ⟨90,90,0⟩)) (.fork .six 2 (.fork .four 2 (.leaf ⟨54,54,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩)) (.leaf ⟨54,54,0⟩)) (.leaf ⟨72,72,0⟩))) (.leaf ⟨72,72,0⟩))) (.leaf ⟨96,96,0⟩)) (.leaf ⟨72,72,0⟩)))) (.leaf ⟨72,72,0⟩))) (.leaf ⟨41,41,0⟩))) (.leaf ⟨40,40,0⟩))) (.leaf ⟨72,72,0⟩))) (.leaf ⟨72,72,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨78,78,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨55,55,0⟩) (.fork .seven 3 (.fork .seven 1 (.fork .eight 0 (.leaf ⟨78,78,0⟩) (.fork .one 3 (.leaf ⟨97,97,0⟩) (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .five 1 (.fork .four 2 (.fork .one 4 (.leaf ⟨85,85,0⟩) (.fork .three 2 (.leaf ⟨84,84,0⟩) (.fork .one 5 (.leaf ⟨30,30,0⟩) (.leaf ⟨31,31,0⟩)))) (.leaf ⟨86,56,37⟩)) (.fork .four 2 (.leaf ⟨57,57,0⟩) (.fork .two 4 (.fork .one 4 (.leaf ⟨70,70,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨43,43,0⟩) (.leaf ⟨76,76,0⟩)) (.leaf ⟨88,88,0⟩))) (.leaf ⟨76,76,0⟩)))) (.leaf ⟨21,21,0⟩)) (.fork .one 5 (.leaf ⟨97,97,0⟩) (.fork .three 3 (.fork .two 4 (.fork .five 2 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.fork .three 2 (.leaf ⟨8,8,0⟩) (.fork .four 2 (.leaf ⟨37,37,0⟩) (.fork .two 3 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩))))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨23,23,0⟩)))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨94,94,0⟩)) (.leaf ⟨23,23,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .six 3 (.fork .two 2 (.leaf ⟨22,22,0⟩) (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .one 4 (.leaf ⟨32,32,0⟩) (.fork .two 4 (.fork .six 2 (.fork .three 2 (.leaf ⟨59,59,0⟩) (.fork .eight 0 (.fork .one 5 (.leaf ⟨98,98,0⟩) (.fork .four 2 (.leaf ⟨87,87,0⟩) (.fork .two 3 (.leaf ⟨58,58,0⟩) (.leaf ⟨91,92,37⟩)))) (.fork .five 2 (.fork .nine 0 (.fork .one 5 (.leaf ⟨98,98,0⟩) (.fork .four 2 (.leaf ⟨87,87,0⟩) (.fork .two 3 (.leaf ⟨58,58,0⟩) (.leaf ⟨91,92,37⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨87,87,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .two 3 (.leaf ⟨58,58,0⟩) (.leaf ⟨91,92,37⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨87,87,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .two 3 (.leaf ⟨58,58,0⟩) (.leaf ⟨91,92,37⟩))))) (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨59,59,0⟩))))) (.leaf ⟨44,44,0⟩)) (.leaf ⟨59,59,0⟩))) (.leaf ⟨93,93,0⟩)) (.leaf ⟨94,94,0⟩)) (.fork .five 3 (.fork .three 2 (.leaf ⟨60,60,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨61,61,0⟩) (.fork .two 3 (.leaf ⟨22,22,0⟩) (.fork .one 4 (.leaf ⟨98,98,0⟩) (.fork .three 4 (.fork .three 3 (.leaf ⟨60,60,0⟩) (.fork .two 4 (.fork .four 3 (.leaf ⟨35,35,0⟩) (.leaf ⟨63,63,0⟩)) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩))))) (.fork .four 3 (.fork .two 4 (.fork .three 3 (.fork .ten 1 (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨25,25,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨60,60,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨25,25,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨60,60,0⟩)))) (.fork .four 2 (.fork .two 3 (.leaf ⟨25,25,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨60,60,0⟩)))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨38,38,0⟩))) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨60,60,0⟩)) (.leaf ⟨63,63,0⟩)) (.leaf ⟨77,77,0⟩))) (.fork .two 4 (.leaf ⟨63,63,0⟩) (.leaf ⟨77,77,0⟩))) (.leaf ⟨38,38,0⟩))) (.leaf ⟨38,38,0⟩))) (.fork .eight 1 (.leaf ⟨34,24,37⟩) (.leaf ⟨77,77,0⟩))) (.leaf ⟨38,38,0⟩))) (.leaf ⟨38,38,0⟩))) (.leaf ⟨38,38,0⟩))) (.leaf ⟨77,77,0⟩))) (.leaf ⟨38,38,0⟩),
  .fork .nine 0 (.leaf ⟨67,67,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨95,95,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨64,64,0⟩) (.fork .seven 1 (.leaf ⟨10,10,0⟩) (.fork .two 2 (.leaf ⟨12,12,0⟩) (.fork .seven 3 (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨16,16,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨11,11,0⟩)) (.leaf ⟨66,66,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨73,73,0⟩))) (.fork .five 3 (.fork .three 2 (.leaf ⟨15,15,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .three 5 (.fork .nine 1 (.fork .four 2 (.leaf ⟨45,45,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨65,65,0⟩) (.leaf ⟨14,14,0⟩)) (.leaf ⟨73,73,0⟩))) (.fork .ten 1 (.fork .three 3 (.leaf ⟨45,45,0⟩) (.leaf ⟨45,45,0⟩)) (.fork .four 2 (.leaf ⟨26,26,0⟩) (.fork .two 3 (.leaf ⟨46,46,0⟩) (.fork .three 3 (.leaf ⟨47,47,0⟩) (.fork .four 3 (.leaf ⟨26,26,0⟩) (.fork .two 4 (.leaf ⟨46,46,0⟩) (.leaf ⟨47,47,0⟩)))))))) (.leaf ⟨18,18,0⟩)) (.fork .nine 1 (.leaf ⟨73,73,0⟩) (.fork .ten 1 (.leaf ⟨45,45,0⟩) (.fork .three 3 (.leaf ⟨26,26,0⟩) (.leaf ⟨68,68,0⟩))))) (.fork .nine 1 (.leaf ⟨67,67,0⟩) (.fork .ten 1 (.leaf ⟨45,45,0⟩) (.leaf ⟨26,26,0⟩)))) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩))) (.fork .nine 1 (.leaf ⟨67,67,0⟩) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩)) (.leaf ⟨71,71,0⟩))))) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩))]

theorem passes102 : screen (selection refs102) case102 trees102 := by decide +kernel

#print axioms passes102

def case103 : Point := ⟨⟨true,true⟩,⟨5,6⟩,0⟩
def refs103 : List ℕ := [
  17,35,57,58,59,98,99,104,105,106,107,108,109,110,111,115,119,120,121,125,
  126,129,131,132,133,134,135,136,137,139,141,142,143,145,146,233,270,341,344,347,
  350,351,353,354,355,356,358,359,360,364,365,366,367,369,370,371,372,373,374,375,
  376,377,379,380,381,382,388,393,394,420,435,436,439,440,441,444,446,449,451,452,
  453,454,455,456,457,458,459,460,461,462,463,464,465,469]
def trees103 : List Tree := [
  .leaf ⟨15,15,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨39,39,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨61,61,0⟩) (.fork .one 2 (.leaf ⟨21,21,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 4 (.fork .one 3 (.leaf ⟨35,35,0⟩) (.fork .five 2 (.fork .four 3 (.fork .five 1 (.fork .one 4 (.leaf ⟨70,70,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.leaf ⟨82,82,0⟩) (.fork .one 5 (.leaf ⟨70,70,0⟩) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩)) (.leaf ⟨72,72,0⟩)) (.leaf ⟨74,74,0⟩))) (.fork .four 2 (.leaf ⟨40,40,0⟩) (.leaf ⟨72,72,0⟩))) (.leaf ⟨72,72,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨41,41,0⟩)) (.fork .four 3 (.fork .two 4 (.fork .four 2 (.fork .two 2 (.leaf ⟨42,42,0⟩) (.leaf ⟨65,65,0⟩)) (.leaf ⟨73,73,0⟩)) (.leaf ⟨65,65,0⟩)) (.leaf ⟨77,77,0⟩))) (.leaf ⟨1,1,0⟩)))) (.leaf ⟨77,77,0⟩)) (.leaf ⟨77,77,0⟩)) (.fork .three 4 (.fork .one 3 (.leaf ⟨21,21,0⟩) (.fork .seven 2 (.fork .three 2 (.leaf ⟨43,43,0⟩) (.fork .five 3 (.fork .eight 0 (.leaf ⟨61,61,0⟩) (.fork .two 5 (.fork .eight 1 (.fork .six 2 (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .one 5 (.leaf ⟨21,21,0⟩) (.fork .four 2 (.leaf ⟨30,30,0⟩) (.leaf ⟨83,84,37⟩))) (.leaf ⟨86,86,0⟩)) (.leaf ⟨44,44,0⟩)) (.leaf ⟨77,77,0⟩)) (.leaf ⟨77,77,0⟩)) (.fork .six 2 (.fork .four 2 (.leaf ⟨44,44,0⟩) (.fork .one 4 (.leaf ⟨93,93,0⟩) (.fork .two 4 (.fork .five 2 (.fork .four 3 (.fork .three 3 (.fork .two 3 (.leaf ⟨85,85,0⟩) (.leaf ⟨86,86,0⟩)) (.leaf ⟨44,44,0⟩)) (.leaf ⟨63,63,0⟩)) (.leaf ⟨85,85,0⟩)) (.leaf ⟨86,86,0⟩)))) (.leaf ⟨63,63,0⟩))) (.leaf ⟨86,86,0⟩))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨86,86,0⟩))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨63,63,0⟩))) (.leaf ⟨63,63,0⟩))) (.leaf ⟨63,63,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨69,69,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨45,45,0⟩) (.fork .seven 3 (.fork .seven 1 (.fork .one 4 (.leaf ⟨88,88,0⟩) (.fork .eight 0 (.leaf ⟨69,69,0⟩) (.fork .six 2 (.fork .four 4 (.fork .five 3 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .five 1 (.fork .two 4 (.fork .four 2 (.fork .three 2 (.leaf ⟨87,87,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.leaf ⟨24,24,0⟩))) (.leaf ⟨75,46,38⟩)) (.leaf ⟨75,46,37⟩)) (.fork .four 2 (.leaf ⟨47,47,0⟩) (.fork .two 4 (.leaf ⟨76,76,0⟩) (.fork .three 4 (.leaf ⟨66,66,0⟩) (.leaf ⟨16,16,0⟩))))) (.leaf ⟨16,16,0⟩)) (.fork .one 5 (.leaf ⟨88,88,0⟩) (.fork .three 3 (.fork .four 2 (.leaf ⟨31,31,0⟩) (.leaf ⟨50,50,0⟩)) (.leaf ⟨18,18,0⟩)))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨18,18,0⟩)) (.leaf ⟨80,80,0⟩)) (.leaf ⟨18,18,0⟩)))) (.fork .four 4 (.fork .six 3 (.fork .two 2 (.leaf ⟨49,49,0⟩) (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.fork .one 4 (.leaf ⟨25,25,0⟩) (.fork .two 4 (.fork .six 2 (.fork .three 2 (.leaf ⟨51,51,0⟩) (.fork .eight 0 (.fork .one 5 (.leaf ⟨89,89,0⟩) (.fork .four 2 (.leaf ⟨26,26,0⟩) (.fork .two 3 (.leaf ⟨90,91,37⟩) (.leaf ⟨28,78,37⟩)))) (.fork .five 2 (.fork .nine 0 (.fork .one 5 (.leaf ⟨89,89,0⟩) (.fork .four 2 (.leaf ⟨26,26,0⟩) (.fork .two 3 (.leaf ⟨90,91,37⟩) (.leaf ⟨28,78,37⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨23,23,0⟩) (.leaf ⟨26,26,0⟩)) (.leaf ⟨26,26,0⟩)) (.fork .two 3 (.leaf ⟨90,91,37⟩) (.leaf ⟨28,78,37⟩))) (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨23,23,0⟩) (.leaf ⟨26,26,0⟩)) (.leaf ⟨26,26,0⟩)) (.fork .two 3 (.leaf ⟨90,91,37⟩) (.leaf ⟨28,78,37⟩))))) (.fork .two 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨51,51,0⟩))))) (.leaf ⟨37,37,0⟩)) (.leaf ⟨51,51,0⟩))) (.leaf ⟨79,79,0⟩)) (.fork .five 3 (.fork .three 2 (.leaf ⟨52,52,0⟩) (.fork .three 5 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .three 3 (.fork .two 3 (.fork .one 4 (.leaf ⟨48,48,0⟩) (.fork .four 2 (.leaf ⟨32,32,0⟩) (.leaf ⟨49,49,0⟩))) (.leaf ⟨92,92,0⟩)) (.leaf ⟨29,29,0⟩)) (.fork .two 4 (.fork .four 3 (.fork .two 3 (.fork .four 2 (.leaf ⟨19,19,0⟩) (.leaf ⟨49,49,0⟩)) (.leaf ⟨53,53,0⟩)) (.leaf ⟨34,34,0⟩)) (.leaf ⟨53,53,0⟩))) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨17,17,0⟩) (.leaf ⟨33,33,0⟩)) (.leaf ⟨54,54,0⟩)) (.leaf ⟨67,67,0⟩))) (.fork .two 4 (.leaf ⟨54,54,0⟩) (.leaf ⟨53,53,0⟩))) (.leaf ⟨67,67,0⟩))) (.leaf ⟨34,34,0⟩))) (.fork .eight 1 (.leaf ⟨79,79,0⟩) (.leaf ⟨67,67,0⟩)))) (.leaf ⟨34,34,0⟩)) (.leaf ⟨67,67,0⟩))) (.leaf ⟨34,34,0⟩))) (.leaf ⟨67,67,0⟩))) (.leaf ⟨34,34,0⟩),
  .fork .nine 0 (.leaf ⟨59,59,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨81,81,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨55,55,0⟩) (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨9,9,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨58,58,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨57,57,0⟩)) (.leaf ⟨58,58,0⟩)) (.leaf ⟨64,64,0⟩))) (.fork .three 2 (.leaf ⟨12,12,0⟩) (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨56,56,0⟩) (.leaf ⟨11,11,0⟩)) (.leaf ⟨64,64,0⟩))) (.fork .four 3 (.fork .ten 1 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.leaf ⟨68,68,0⟩) (.leaf ⟨60,60,0⟩))) (.leaf ⟨62,62,0⟩))) (.fork .nine 1 (.leaf ⟨64,64,0⟩) (.fork .ten 1 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.leaf ⟨20,20,0⟩) (.leaf ⟨60,60,0⟩))))) (.fork .nine 1 (.leaf ⟨59,59,0⟩) (.fork .three 3 (.leaf ⟨12,12,0⟩) (.leaf ⟨62,62,0⟩)))))) (.fork .eight 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨62,62,0⟩))) (.leaf ⟨62,62,0⟩))) (.leaf ⟨62,62,0⟩)))) (.leaf ⟨62,62,0⟩))) (.leaf ⟨62,62,0⟩))]

theorem passes103 : screen (selection refs103) case103 trees103 := by decide +kernel

#print axioms passes103

def case104 : Point := ⟨⟨true,true⟩,⟨5,7⟩,0⟩
def refs104 : List ℕ := [
  17,57,58,59,99,104,106,115,120,121,129,139,146,235,270,341,344,347,352,353,
  356,358,362,363,364,365,366,367,369,370,371,373,374,375,376,377,378,379,382,388,
  393,394,420,440,441,444,446,449,453,459,469]
def trees104 : List Tree := [
  .leaf ⟨7,7,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨17,17,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .six 3 (.fork .one 2 (.leaf ⟨10,10,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨35,35,0⟩) (.fork .five 1 (.leaf ⟨44,44,0⟩) (.fork .one 3 (.leaf ⟨50,50,0⟩) (.fork .four 3 (.fork .three 4 (.fork .two 4 (.fork .four 2 (.fork .two 2 (.leaf ⟨19,19,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨43,43,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨14,14,0⟩)) (.leaf ⟨47,47,0⟩))))) (.leaf ⟨47,47,0⟩)) (.leaf ⟨47,47,0⟩)) (.leaf ⟨47,47,0⟩)) (.fork .three 3 (.fork .two 2 (.leaf ⟨18,18,0⟩) (.leaf ⟨49,49,0⟩)) (.leaf ⟨14,14,0⟩))) (.leaf ⟨13,13,0⟩))) (.leaf ⟨13,13,0⟩)))) (.leaf ⟨14,14,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨42,42,0⟩) (.fork .six 3 (.fork .four 1 (.leaf ⟨20,20,0⟩) (.fork .five 1 (.leaf ⟨45,21,37⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .one 4 (.leaf ⟨36,36,0⟩) (.fork .four 3 (.fork .eight 0 (.leaf ⟨42,42,0⟩) (.fork .three 4 (.fork .six 2 (.fork .two 5 (.fork .two 2 (.leaf ⟨23,23,0⟩) (.fork .three 2 (.leaf ⟨25,25,0⟩) (.fork .six 1 (.fork .two 4 (.leaf ⟨46,46,0⟩) (.leaf ⟨39,39,0⟩)) (.fork .one 5 (.leaf ⟨36,36,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨25,25,0⟩)) (.leaf ⟨9,9,0⟩)))))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨9,9,0⟩)) (.leaf ⟨9,9,0⟩))) (.leaf ⟨48,48,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨24,24,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .four 2 (.fork .three 2 (.leaf ⟨26,26,0⟩) (.leaf ⟨15,15,0⟩)) (.leaf ⟨48,48,0⟩)) (.fork .four 3 (.fork .two 4 (.fork .five 2 (.fork .three 2 (.leaf ⟨27,27,0⟩) (.fork .two 3 (.leaf ⟨24,24,0⟩) (.fork .nine 1 (.leaf ⟨11,11,0⟩) (.leaf ⟨28,28,0⟩)))) (.leaf ⟨29,29,0⟩)) (.leaf ⟨28,28,0⟩)) (.leaf ⟨40,40,0⟩))) (.fork .two 3 (.leaf ⟨8,8,0⟩) (.leaf ⟨40,40,0⟩))) (.leaf ⟨40,40,0⟩))) (.leaf ⟨40,40,0⟩))) (.leaf ⟨40,40,0⟩)) (.leaf ⟨12,12,0⟩)))) (.leaf ⟨12,12,0⟩))) (.leaf ⟨12,12,0⟩),
  .fork .nine 0 (.leaf ⟨33,33,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨30,30,0⟩) (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨6,6,0⟩) (.fork .three 2 (.leaf ⟨41,41,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .three 3 (.leaf ⟨31,31,0⟩) (.leaf ⟨32,32,0⟩)) (.fork .four 3 (.fork .ten 1 (.leaf ⟨16,16,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨37,37,0⟩))) (.leaf ⟨37,37,0⟩)))) (.leaf ⟨37,37,0⟩)))) (.leaf ⟨37,37,0⟩))]

theorem passes104 : screen (selection refs104) case104 trees104 := by decide +kernel

#print axioms passes104

def case105 : Point := ⟨⟨true,true⟩,⟨5,8⟩,0⟩
def refs105 : List ℕ := [
  0,17,57,58,59,99,104,116,139,142,251,270,344,347,356,358,364,365,366,369,
  371,375,376,377,379,382,390,393,394,420,441,444,452,458,459,461,462,463,465]
def trees105 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨13,13,0⟩) (.fork .five 1 (.fork .two 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨30,30,0⟩)) (.fork .two 3 (.fork .seven 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨10,10,0⟩)) (.leaf ⟨33,33,0⟩)) (.fork .three 4 (.fork .seven 1 (.fork .three 2 (.leaf ⟨7,7,0⟩) (.fork .eight 0 (.leaf ⟨23,23,0⟩) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨34,34,0⟩)) (.leaf ⟨11,11,0⟩))))) (.leaf ⟨11,11,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨29,29,0⟩) (.fork .five 3 (.fork .four 1 (.leaf ⟨14,14,0⟩) (.fork .five 1 (.leaf ⟨31,15,40⟩) (.fork .four 4 (.fork .seven 1 (.fork .one 5 (.leaf ⟨35,35,0⟩) (.fork .three 3 (.fork .four 2 (.leaf ⟨9,9,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨32,32,0⟩))) (.fork .four 3 (.fork .two 2 (.leaf ⟨16,16,0⟩) (.fork .nine 1 (.fork .one 4 (.leaf ⟨36,36,0⟩) (.fork .three 3 (.fork .eight 0 (.fork .two 3 (.leaf ⟨37,26,38⟩) (.leaf ⟨18,18,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨19,19,0⟩))) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩),
  .fork .nine 0 (.leaf ⟨21,21,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨20,20,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨28,28,0⟩) (.fork .ten 1 (.leaf ⟨12,12,0⟩) (.leaf ⟨22,22,0⟩))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩))]

theorem passes105 : screen (selection refs105) case105 trees105 := by decide +kernel

#print axioms passes105

def case106 : Point := ⟨⟨true,true⟩,⟨5,9⟩,0⟩
def refs106 : List ℕ := [
  0,57,58,59,99,130,139,251,270,347,353,358,360,364,365,369,371,373,374,375,
  379,393,394,420,441,444,465]
def trees106 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .two 2 (.leaf ⟨9,9,0⟩) (.leaf ⟨24,24,0⟩)) (.fork .two 5 (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .two 3 (.leaf ⟨10,10,0⟩) (.leaf ⟨8,8,0⟩))) (.fork .three 2 (.leaf ⟨5,5,0⟩) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨8,8,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨23,23,0⟩) (.fork .five 1 (.leaf ⟨25,11,39⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨13,13,0⟩) (.fork .four 4 (.fork .nine 1 (.fork .one 3 (.leaf ⟨12,12,0⟩) (.fork .three 4 (.fork .seven 1 (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨14,14,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨6,6,0⟩))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩)))) (.leaf ⟨21,21,0⟩),
  .fork .nine 0 (.leaf ⟨19,19,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨16,16,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .eight 1 (.fork .two 3 (.leaf ⟨17,17,0⟩) (.leaf ⟨18,18,0⟩)) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩))]

theorem passes106 : screen (selection refs106) case106 trees106 := by decide +kernel

#print axioms passes106

end Erdos151.Cap21.Limit.Sorted
