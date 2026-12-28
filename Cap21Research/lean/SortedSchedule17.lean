import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case97 : Point := ⟨⟨true,true⟩,⟨4,5⟩,3⟩
def refs97 : List ℕ := [
  17,35,57,58,59,98,99,100,101,104,105,106,107,108,109,110,111,114,115,116,
  119,120,121,125,126,129,130,132,133,134,135,138,139,142,146,233,235,270,339,340,
  341,344,345,346,347,349,350,351,353,354,355,356,358,359,362,363,364,365,366,367,
  368,369,370,371,372,373,375,376,377,378,379,380,381,382,383,388,390,393,420,434,
  435,436,437,438,439,440,442,443,444,445,446,448,449,450,451,452,453,454,459,461,
  462,469]
def trees97 : List Tree := [
  .leaf ⟨18,18,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨44,44,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .four 5 (.fork .eight 0 (.leaf ⟨68,68,0⟩) (.fork .four 4 (.fork .one 2 (.leaf ⟨25,25,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 4 (.fork .one 3 (.leaf ⟨35,35,0⟩) (.fork .five 2 (.fork .four 3 (.fork .five 1 (.fork .four 2 (.fork .three 2 (.leaf ⟨79,79,0⟩) (.fork .one 5 (.leaf ⟨80,80,0⟩) (.leaf ⟨81,81,0⟩))) (.leaf ⟨83,45,37⟩)) (.fork .four 2 (.leaf ⟨46,46,0⟩) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨47,47,0⟩)))) (.leaf ⟨84,84,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨47,47,0⟩)) (.fork .one 3 (.leaf ⟨25,25,0⟩) (.fork .three 4 (.fork .four 3 (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 2 (.leaf ⟨48,48,0⟩) (.fork .four 2 (.leaf ⟨73,73,0⟩) (.fork .two 3 (.leaf ⟨85,85,0⟩) (.leaf ⟨19,19,0⟩)))) (.leaf ⟨74,74,0⟩)) (.leaf ⟨74,74,0⟩)) (.leaf ⟨73,73,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨1,1,0⟩)))) (.leaf ⟨1,1,0⟩))) (.leaf ⟨92,92,0⟩))) (.leaf ⟨92,92,0⟩)) (.fork .three 4 (.fork .one 3 (.leaf ⟨25,25,0⟩) (.fork .five 3 (.fork .three 2 (.leaf ⟨49,49,0⟩) (.fork .eight 0 (.leaf ⟨68,68,0⟩) (.fork .seven 2 (.fork .two 5 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .one 4 (.leaf ⟨101,101,0⟩) (.fork .two 4 (.fork .six 2 (.fork .five 2 (.fork .nine 0 (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨25,25,0⟩) (.leaf ⟨82,82,0⟩)) (.leaf ⟨50,50,0⟩)) (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨49,49,0⟩))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨25,25,0⟩) (.leaf ⟨82,82,0⟩)) (.leaf ⟨50,50,0⟩)) (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨49,49,0⟩))) (.fork .four 2 (.fork .two 3 (.fork .one 5 (.leaf ⟨25,25,0⟩) (.leaf ⟨82,82,0⟩)) (.leaf ⟨50,50,0⟩)) (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨49,49,0⟩))))) (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨26,26,0⟩))) (.leaf ⟨26,26,0⟩)) (.leaf ⟨49,49,0⟩))) (.leaf ⟨91,91,0⟩)) (.leaf ⟨92,92,0⟩)) (.fork .six 2 (.fork .four 2 (.leaf ⟨50,50,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨49,49,0⟩)) (.leaf ⟨50,50,0⟩)) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩))) (.leaf ⟨98,98,0⟩)) (.leaf ⟨71,71,0⟩)))) (.leaf ⟨71,71,0⟩))) (.leaf ⟨37,37,0⟩))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨71,71,0⟩))) (.leaf ⟨71,71,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨78,78,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨51,51,0⟩) (.fork .seven 3 (.fork .seven 1 (.fork .eight 0 (.leaf ⟨78,78,0⟩) (.fork .one 3 (.leaf ⟨99,99,0⟩) (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .five 1 (.fork .four 2 (.fork .one 4 (.leaf ⟨87,87,0⟩) (.fork .three 2 (.leaf ⟨86,86,0⟩) (.fork .one 5 (.leaf ⟨87,87,0⟩) (.leaf ⟨28,28,0⟩)))) (.leaf ⟨88,52,37⟩)) (.fork .four 2 (.leaf ⟨53,53,0⟩) (.fork .two 4 (.fork .one 4 (.leaf ⟨69,69,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨75,75,0⟩)) (.leaf ⟨90,90,0⟩))) (.leaf ⟨75,75,0⟩)))) (.leaf ⟨20,20,0⟩)) (.fork .one 5 (.leaf ⟨99,99,0⟩) (.fork .three 3 (.fork .two 4 (.fork .five 2 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.fork .three 2 (.leaf ⟨57,57,0⟩) (.fork .four 2 (.leaf ⟨33,33,0⟩) (.fork .two 3 (.leaf ⟨54,54,0⟩) (.leaf ⟨8,8,0⟩))))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨22,22,0⟩)))) (.leaf ⟨22,22,0⟩)) (.leaf ⟨96,96,0⟩)) (.leaf ⟨22,22,0⟩)) (.leaf ⟨22,22,0⟩)))) (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .one 3 (.leaf ⟨27,27,0⟩) (.fork .three 2 (.leaf ⟨58,58,0⟩) (.fork .one 4 (.leaf ⟨29,29,0⟩) (.fork .two 4 (.fork .six 2 (.fork .eight 0 (.fork .one 5 (.leaf ⟨100,100,0⟩) (.fork .four 2 (.leaf ⟨89,89,0⟩) (.fork .two 3 (.leaf ⟨55,55,0⟩) (.leaf ⟨93,94,37⟩)))) (.fork .five 2 (.fork .nine 0 (.fork .one 5 (.leaf ⟨100,100,0⟩) (.fork .four 2 (.leaf ⟨89,89,0⟩) (.fork .two 3 (.leaf ⟨55,55,0⟩) (.leaf ⟨93,94,37⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨89,89,0⟩) (.leaf ⟨30,30,0⟩)) (.fork .two 3 (.leaf ⟨55,55,0⟩) (.leaf ⟨93,94,37⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨89,89,0⟩) (.leaf ⟨30,30,0⟩)) (.fork .two 3 (.leaf ⟨55,55,0⟩) (.leaf ⟨93,94,37⟩))))) (.fork .two 3 (.leaf ⟨21,21,0⟩) (.leaf ⟨58,58,0⟩)))) (.leaf ⟨40,40,0⟩)) (.leaf ⟨58,58,0⟩))))) (.leaf ⟨95,95,0⟩)) (.leaf ⟨96,96,0⟩)) (.fork .five 3 (.fork .two 2 (.leaf ⟨21,21,0⟩) (.fork .three 2 (.leaf ⟨59,59,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨60,60,0⟩) (.fork .two 3 (.leaf ⟨56,56,0⟩) (.fork .one 4 (.leaf ⟨100,100,0⟩) (.fork .three 4 (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 4 (.fork .four 3 (.leaf ⟨60,60,0⟩) (.leaf ⟨62,62,0⟩)) (.leaf ⟨32,32,0⟩))) (.leaf ⟨32,32,0⟩))))) (.fork .three 4 (.fork .two 5 (.fork .ten 1 (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 3 (.leaf ⟨56,56,0⟩) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.fork .two 4 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨77,77,0⟩)))))) (.fork .four 2 (.fork .two 3 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 3 (.leaf ⟨56,56,0⟩) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.fork .two 4 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨77,77,0⟩))))))) (.fork .four 2 (.fork .two 3 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 3 (.leaf ⟨56,56,0⟩) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.fork .two 4 (.leaf ⟨23,23,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨77,77,0⟩))))))) (.leaf ⟨61,61,0⟩)) (.leaf ⟨61,61,0⟩))) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨21,21,0⟩) (.leaf ⟨59,59,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨77,77,0⟩))) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨77,77,0⟩))) (.leaf ⟨77,77,0⟩)))) (.leaf ⟨77,77,0⟩))) (.fork .eight 1 (.leaf ⟨31,76,37⟩) (.leaf ⟨77,77,0⟩))) (.leaf ⟨77,77,0⟩))) (.leaf ⟨34,34,0⟩))) (.leaf ⟨77,77,0⟩))) (.leaf ⟨77,77,0⟩),
  .fork .nine 0 (.leaf ⟨66,66,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨97,97,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨63,63,0⟩) (.fork .seven 1 (.leaf ⟨9,9,0⟩) (.fork .two 2 (.leaf ⟨11,11,0⟩) (.fork .seven 3 (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨15,15,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨12,12,0⟩) (.leaf ⟨16,16,0⟩)) (.leaf ⟨10,10,0⟩)) (.leaf ⟨65,65,0⟩)) (.leaf ⟨16,16,0⟩)) (.leaf ⟨72,72,0⟩))) (.fork .five 3 (.fork .three 2 (.leaf ⟨14,14,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨41,41,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨64,64,0⟩) (.leaf ⟨13,13,0⟩)) (.leaf ⟨72,72,0⟩))) (.fork .three 5 (.fork .ten 1 (.fork .three 3 (.leaf ⟨41,41,0⟩) (.leaf ⟨41,41,0⟩)) (.fork .four 2 (.leaf ⟨24,24,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.fork .three 3 (.leaf ⟨43,43,0⟩) (.fork .four 3 (.leaf ⟨67,67,0⟩) (.fork .two 4 (.leaf ⟨42,42,0⟩) (.leaf ⟨43,43,0⟩))))))) (.leaf ⟨17,17,0⟩))) (.fork .nine 1 (.leaf ⟨72,72,0⟩) (.fork .ten 1 (.leaf ⟨41,41,0⟩) (.fork .three 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨67,67,0⟩))))) (.fork .nine 1 (.leaf ⟨66,66,0⟩) (.fork .ten 1 (.leaf ⟨41,41,0⟩) (.fork .three 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨24,24,0⟩))))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨70,70,0⟩))) (.fork .nine 1 (.leaf ⟨66,66,0⟩) (.leaf ⟨70,70,0⟩))) (.leaf ⟨70,70,0⟩)) (.leaf ⟨70,70,0⟩))))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨70,70,0⟩))]

theorem passes97 : screen (selection refs97) case97 trees97 := by decide +kernel

#print axioms passes97

def case98 : Point := ⟨⟨true,true⟩,⟨4,6⟩,0⟩
def refs98 : List ℕ := [
  17,35,57,58,59,98,99,102,104,106,110,111,115,119,120,121,125,129,134,135,
  139,142,146,233,235,270,343,344,346,347,350,351,353,354,355,356,358,359,363,364,
  365,366,367,368,369,371,372,373,374,375,376,377,379,380,381,382,383,388,393,394,
  420,437,439,444,445,446,448,449,452,453,458,459,461,462,469]
def trees98 : List Tree := [
  .leaf ⟨12,12,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨29,29,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨51,51,0⟩) (.fork .one 2 (.leaf ⟨17,17,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 4 (.fork .one 3 (.leaf ⟨23,23,0⟩) (.fork .five 2 (.fork .four 3 (.fork .two 3 (.fork .four 2 (.fork .five 1 (.leaf ⟨29,29,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨31,31,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨31,31,0⟩)) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .three 2 (.leaf ⟨55,55,0⟩) (.leaf ⟨56,56,0⟩)) (.leaf ⟨55,55,0⟩)) (.leaf ⟨66,66,0⟩)) (.leaf ⟨67,67,0⟩))) (.leaf ⟨1,1,0⟩)))) (.leaf ⟨67,67,0⟩)) (.leaf ⟨67,67,0⟩)) (.fork .one 4 (.leaf ⟨74,74,0⟩) (.fork .three 4 (.fork .two 4 (.fork .seven 2 (.fork .three 2 (.leaf ⟨33,33,0⟩) (.fork .five 3 (.fork .eight 0 (.leaf ⟨51,51,0⟩) (.fork .six 2 (.fork .eight 1 (.fork .four 2 (.leaf ⟨61,61,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨32,32,0⟩) (.leaf ⟨33,33,0⟩)) (.leaf ⟨67,67,0⟩))) (.fork .five 2 (.fork .four 2 (.leaf ⟨34,34,0⟩) (.fork .four 3 (.fork .two 3 (.leaf ⟨32,32,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨53,53,0⟩))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨32,32,0⟩)) (.leaf ⟨71,71,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨53,53,0⟩))) (.leaf ⟨53,53,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨60,60,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨35,35,0⟩) (.fork .seven 3 (.fork .four 5 (.fork .seven 1 (.fork .one 4 (.leaf ⟨72,72,0⟩) (.fork .eight 0 (.leaf ⟨60,60,0⟩) (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .five 1 (.fork .three 2 (.leaf ⟨35,35,0⟩) (.leaf ⟨63,36,37⟩)) (.fork .four 2 (.leaf ⟨37,37,0⟩) (.fork .two 4 (.leaf ⟨65,65,0⟩) (.leaf ⟨57,57,0⟩)))) (.leaf ⟨13,13,0⟩)) (.fork .one 5 (.leaf ⟨72,72,0⟩) (.fork .three 3 (.fork .four 2 (.leaf ⟨21,21,0⟩) (.leaf ⟨40,40,0⟩)) (.leaf ⟨15,15,0⟩)))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨69,69,0⟩)) (.leaf ⟨15,15,0⟩)) (.leaf ⟨15,15,0⟩)))) (.fork .five 3 (.fork .two 2 (.leaf ⟨39,39,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.fork .one 4 (.leaf ⟨18,18,0⟩) (.fork .five 2 (.fork .two 4 (.fork .three 2 (.leaf ⟨41,41,0⟩) (.fork .eight 0 (.fork .one 5 (.leaf ⟨73,73,0⟩) (.fork .four 2 (.leaf ⟨19,19,0⟩) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨41,41,0⟩)))) (.fork .nine 0 (.fork .one 5 (.leaf ⟨73,73,0⟩) (.fork .four 2 (.leaf ⟨19,19,0⟩) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨41,41,0⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨64,64,0⟩) (.leaf ⟨19,19,0⟩)) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨41,41,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨64,64,0⟩) (.leaf ⟨19,19,0⟩)) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨41,41,0⟩))))))) (.leaf ⟨41,41,0⟩)) (.leaf ⟨41,41,0⟩))) (.leaf ⟨68,68,0⟩)) (.fork .four 3 (.fork .three 2 (.leaf ⟨42,42,0⟩) (.fork .three 4 (.fork .two 5 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .one 4 (.leaf ⟨73,73,0⟩) (.fork .four 2 (.leaf ⟨43,43,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨42,42,0⟩)) (.leaf ⟨20,20,0⟩)))) (.fork .two 3 (.fork .four 2 (.leaf ⟨16,16,0⟩) (.leaf ⟨39,39,0⟩)) (.leaf ⟨44,44,0⟩))) (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨58,58,0⟩))) (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨44,44,0⟩))) (.leaf ⟨7,7,0⟩)) (.leaf ⟨44,44,0⟩))) (.leaf ⟨58,58,0⟩))) (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨58,58,0⟩))) (.leaf ⟨58,58,0⟩))) (.leaf ⟨58,58,0⟩))) (.leaf ⟨58,58,0⟩)) (.leaf ⟨22,22,0⟩))) (.leaf ⟨58,58,0⟩))) (.leaf ⟨58,58,0⟩),
  .fork .nine 0 (.leaf ⟨49,49,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨26,26,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨45,45,0⟩) (.fork .seven 1 (.leaf ⟨8,8,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨9,9,0⟩) (.fork .three 2 (.leaf ⟨59,59,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .one 5 (.leaf ⟨10,10,0⟩) (.fork .three 4 (.fork .two 4 (.fork .six 2 (.fork .four 2 (.leaf ⟨27,27,0⟩) (.fork .four 3 (.fork .two 3 (.leaf ⟨46,46,0⟩) (.leaf ⟨48,48,0⟩)) (.leaf ⟨54,54,0⟩))) (.leaf ⟨54,54,0⟩)) (.leaf ⟨47,47,0⟩)) (.leaf ⟨48,48,0⟩))) (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨54,54,0⟩)) (.fork .ten 1 (.leaf ⟨27,27,0⟩) (.fork .four 3 (.leaf ⟨50,50,0⟩) (.leaf ⟨52,52,0⟩)))) (.fork .ten 1 (.leaf ⟨27,27,0⟩) (.fork .three 3 (.leaf ⟨28,28,0⟩) (.leaf ⟨50,50,0⟩)))) (.fork .ten 1 (.leaf ⟨27,27,0⟩) (.leaf ⟨50,50,0⟩)))) (.fork .eight 1 (.leaf ⟨11,11,0⟩) (.leaf ⟨52,52,0⟩))) (.leaf ⟨52,52,0⟩)))) (.leaf ⟨52,52,0⟩)))) (.leaf ⟨52,52,0⟩))) (.leaf ⟨52,52,0⟩))]

theorem passes98 : screen (selection refs98) case98 trees98 := by decide +kernel

#print axioms passes98

def case99 : Point := ⟨⟨true,true⟩,⟨4,7⟩,0⟩
def refs99 : List ℕ := [
  17,57,58,59,99,104,115,136,235,270,344,347,351,353,356,358,359,364,365,367,
  369,371,375,376,377,379,382,393,394,420,441,444,449,452,453,458,459,461,469]
def trees99 : List Tree := [
  .leaf ⟨6,6,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨11,11,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .six 3 (.fork .three 5 (.fork .eight 0 (.leaf ⟨24,24,0⟩) (.fork .five 3 (.fork .five 1 (.leaf ⟨30,30,0⟩) (.fork .one 3 (.leaf ⟨38,38,0⟩) (.fork .three 4 (.fork .six 2 (.fork .two 2 (.leaf ⟨13,13,0⟩) (.fork .six 1 (.leaf ⟨12,12,0⟩) (.fork .two 4 (.fork .eight 1 (.fork .three 3 (.fork .seven 1 (.leaf ⟨26,26,0⟩) (.leaf ⟨36,36,0⟩)) (.leaf ⟨32,32,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨36,36,0⟩)))) (.leaf ⟨36,36,0⟩)) (.leaf ⟨9,9,0⟩)))) (.leaf ⟨9,9,0⟩))) (.leaf ⟨9,9,0⟩)) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨9,9,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨29,29,0⟩) (.fork .four 1 (.leaf ⟨14,14,0⟩) (.fork .five 1 (.leaf ⟨31,15,38⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .one 5 (.leaf ⟨37,37,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .six 1 (.leaf ⟨16,16,0⟩) (.fork .two 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨33,33,0⟩)) (.leaf ⟨34,34,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨17,17,0⟩) (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .two 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .five 2 (.fork .two 4 (.fork .two 3 (.leaf ⟨17,17,0⟩) (.fork .four 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩)) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩)) (.leaf ⟨27,27,0⟩))))) (.leaf ⟨27,27,0⟩),
  .fork .nine 0 (.leaf ⟨22,22,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨21,21,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨28,28,0⟩) (.fork .ten 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨23,23,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩))]

theorem passes99 : screen (selection refs99) case99 trees99 := by decide +kernel

#print axioms passes99

def case100 : Point := ⟨⟨true,true⟩,⟨4,8⟩,0⟩
def refs100 : List ℕ := [
  0,17,57,58,59,99,104,116,139,251,270,341,347,351,353,358,359,360,364,366,
  369,371,375,379,381,393,394,420,441,444,449,453,459,465]
def trees100 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .four 2 (.leaf ⟨12,12,0⟩) (.leaf ⟨28,28,0⟩)) (.fork .two 3 (.fork .seven 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨9,9,0⟩)) (.leaf ⟨14,14,0⟩)) (.fork .three 4 (.fork .seven 1 (.fork .three 2 (.leaf ⟨7,7,0⟩) (.fork .six 1 (.leaf ⟨13,13,0⟩) (.leaf ⟨30,30,0⟩))) (.leaf ⟨32,32,0⟩)) (.leaf ⟨10,10,0⟩)))) (.leaf ⟨10,10,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨27,27,0⟩) (.fork .five 1 (.leaf ⟨29,15,37⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨18,18,0⟩) (.fork .four 4 (.fork .nine 1 (.fork .one 3 (.leaf ⟨17,17,0⟩) (.fork .three 5 (.fork .eight 1 (.fork .four 2 (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .six 1 (.leaf ⟨16,16,0⟩) (.leaf ⟨11,11,0⟩))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨33,33,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨20,20,0⟩)) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩),
  .fork .nine 0 (.leaf ⟨22,22,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨21,21,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .five 2 (.fork .three 2 (.leaf ⟨26,26,0⟩) (.fork .nine 1 (.leaf ⟨24,24,0⟩) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩))]

theorem passes100 : screen (selection refs100) case100 trees100 := by decide +kernel

#print axioms passes100

def case101 : Point := ⟨⟨true,true⟩,⟨4,9⟩,0⟩
def refs101 : List ℕ := [
  0,17,57,58,59,99,104,251,270,343,347,358,364,375,377,379,393,420,441,444,
  449,453,458,463,464]
def trees101 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .five 3 (.fork .two 3 (.fork .eight 0 (.leaf ⟨14,14,0⟩) (.fork .five 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨22,22,0⟩))) (.fork .seven 1 (.fork .three 0 (.leaf ⟨1,1,0⟩) (.fork .five 1 (.leaf ⟨18,18,0⟩) (.fork .two 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨20,20,0⟩)))) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .five 3 (.fork .seven 0 (.leaf ⟨17,17,0⟩) (.fork .five 1 (.leaf ⟨19,11,40⟩) (.fork .seven 2 (.fork .two 2 (.leaf ⟨12,12,0⟩) (.fork .eight 1 (.fork .two 3 (.leaf ⟨23,24,37⟩) (.leaf ⟨21,21,0⟩)) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩)))) (.leaf ⟨16,16,0⟩),
  .fork .nine 0 (.leaf ⟨13,13,0⟩) (.fork .nine 1 (.fork .seven 1 (.fork .five 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨6,6,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨15,15,0⟩))]

theorem passes101 : screen (selection refs101) case101 trees101 := by decide +kernel

#print axioms passes101

end Erdos151.Cap21.Limit.Sorted
