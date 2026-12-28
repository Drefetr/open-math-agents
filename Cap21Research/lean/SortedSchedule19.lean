import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case108 : Point := ⟨⟨true,true⟩,⟨6,6⟩,0⟩
def refs108 : List ℕ := [
  17,35,57,58,59,98,99,104,105,106,107,108,109,110,111,114,115,119,120,121,
  125,126,127,128,129,133,134,135,137,139,140,141,142,143,145,146,233,270,341,344,
  347,350,351,353,354,355,356,358,359,360,364,365,366,367,369,371,373,374,375,376,
  377,379,380,381,382,388,394,420,436,439,440,441,444,446,449,451,452,453,454,455,
  456,457,458,459,460,461,462,463,464,465,469]
def trees108 : List Tree := [
  .leaf ⟨16,16,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨40,40,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨60,60,0⟩) (.fork .one 2 (.leaf ⟨24,24,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 4 (.fork .one 3 (.leaf ⟨36,36,0⟩) (.fork .five 2 (.fork .four 3 (.fork .five 1 (.fork .one 4 (.leaf ⟨23,23,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.leaf ⟨79,79,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨68,68,0⟩)) (.leaf ⟨69,69,0⟩)) (.leaf ⟨71,71,0⟩))) (.fork .four 2 (.leaf ⟨41,41,0⟩) (.leaf ⟨69,69,0⟩))) (.leaf ⟨69,69,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨42,42,0⟩)) (.fork .four 3 (.fork .two 4 (.fork .four 2 (.fork .two 2 (.leaf ⟨43,43,0⟩) (.leaf ⟨64,64,0⟩)) (.leaf ⟨70,70,0⟩)) (.leaf ⟨64,64,0⟩)) (.leaf ⟨74,74,0⟩))) (.leaf ⟨1,1,0⟩)))) (.leaf ⟨74,74,0⟩)) (.leaf ⟨74,74,0⟩)) (.fork .three 4 (.fork .one 3 (.leaf ⟨24,24,0⟩) (.fork .seven 2 (.fork .three 2 (.leaf ⟨44,44,0⟩) (.fork .five 3 (.fork .eight 0 (.leaf ⟨60,60,0⟩) (.fork .two 5 (.fork .eight 1 (.fork .six 2 (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .one 5 (.leaf ⟨24,24,0⟩) (.fork .four 2 (.leaf ⟨31,31,0⟩) (.leaf ⟨80,81,37⟩))) (.leaf ⟨83,83,0⟩)) (.leaf ⟨45,45,0⟩)) (.leaf ⟨74,74,0⟩)) (.leaf ⟨74,74,0⟩)) (.fork .six 2 (.fork .four 2 (.leaf ⟨45,45,0⟩) (.fork .one 4 (.leaf ⟨90,90,0⟩) (.fork .two 4 (.fork .five 2 (.fork .four 3 (.fork .three 3 (.fork .two 3 (.leaf ⟨82,82,0⟩) (.leaf ⟨83,83,0⟩)) (.leaf ⟨45,45,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨82,82,0⟩)) (.leaf ⟨83,83,0⟩)))) (.leaf ⟨62,62,0⟩))) (.leaf ⟨83,83,0⟩))) (.leaf ⟨37,37,0⟩))) (.leaf ⟨83,83,0⟩))) (.leaf ⟨37,37,0⟩))) (.leaf ⟨62,62,0⟩))) (.leaf ⟨62,62,0⟩))) (.leaf ⟨62,62,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨67,67,0⟩) (.fork .six 3 (.fork .four 1 (.leaf ⟨46,46,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .one 4 (.leaf ⟨85,85,0⟩) (.fork .eight 0 (.leaf ⟨67,67,0⟩) (.fork .six 2 (.fork .four 4 (.fork .five 3 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .five 1 (.fork .two 4 (.fork .four 2 (.fork .three 2 (.leaf ⟨84,84,0⟩) (.leaf ⟨25,25,0⟩)) (.leaf ⟨72,47,38⟩)) (.leaf ⟨72,47,37⟩)) (.fork .four 2 (.leaf ⟨48,48,0⟩) (.fork .two 4 (.leaf ⟨73,73,0⟩) (.fork .three 4 (.leaf ⟨65,65,0⟩) (.leaf ⟨17,17,0⟩))))) (.leaf ⟨17,17,0⟩)) (.fork .one 5 (.leaf ⟨85,85,0⟩) (.fork .three 3 (.fork .four 2 (.leaf ⟨32,32,0⟩) (.leaf ⟨51,51,0⟩)) (.leaf ⟨19,19,0⟩)))) (.leaf ⟨19,19,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨77,77,0⟩)) (.leaf ⟨19,19,0⟩)))) (.fork .four 4 (.fork .two 2 (.leaf ⟨50,50,0⟩) (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.fork .one 4 (.leaf ⟨26,26,0⟩) (.fork .two 4 (.fork .six 2 (.fork .three 2 (.leaf ⟨52,52,0⟩) (.fork .eight 0 (.fork .one 5 (.leaf ⟨86,86,0⟩) (.fork .four 2 (.leaf ⟨27,27,0⟩) (.fork .two 3 (.leaf ⟨87,88,37⟩) (.leaf ⟨28,75,37⟩)))) (.fork .five 2 (.fork .nine 0 (.fork .one 5 (.leaf ⟨86,86,0⟩) (.fork .four 2 (.leaf ⟨27,27,0⟩) (.fork .two 3 (.leaf ⟨87,88,37⟩) (.leaf ⟨28,75,37⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .one 5 (.leaf ⟨26,26,0⟩) (.leaf ⟨27,27,0⟩)) (.fork .two 3 (.leaf ⟨87,88,37⟩) (.leaf ⟨28,75,37⟩))) (.fork .four 2 (.fork .one 5 (.leaf ⟨26,26,0⟩) (.leaf ⟨27,27,0⟩)) (.fork .two 3 (.leaf ⟨87,88,37⟩) (.leaf ⟨28,75,37⟩))))) (.fork .two 3 (.leaf ⟨18,18,0⟩) (.leaf ⟨34,34,0⟩))))) (.leaf ⟨38,38,0⟩)) (.leaf ⟨52,52,0⟩))) (.leaf ⟨76,76,0⟩)) (.fork .four 3 (.fork .three 2 (.leaf ⟨53,53,0⟩) (.fork .two 5 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .three 3 (.fork .two 3 (.fork .one 4 (.leaf ⟨49,49,0⟩) (.fork .four 2 (.leaf ⟨33,33,0⟩) (.leaf ⟨18,18,0⟩))) (.leaf ⟨89,89,0⟩)) (.leaf ⟨29,29,0⟩)) (.fork .two 3 (.fork .four 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨18,18,0⟩)) (.leaf ⟨54,54,0⟩))) (.fork .three 3 (.leaf ⟨34,34,0⟩) (.leaf ⟨35,35,0⟩))) (.fork .two 3 (.leaf ⟨18,18,0⟩) (.leaf ⟨54,54,0⟩))) (.leaf ⟨54,54,0⟩))) (.leaf ⟨35,35,0⟩))) (.fork .eight 0 (.leaf ⟨76,76,0⟩) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩),
  .fork .nine 0 (.leaf ⟨58,58,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨78,78,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨55,55,0⟩) (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨9,9,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨57,57,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨56,56,0⟩)) (.leaf ⟨57,57,0⟩)) (.leaf ⟨63,63,0⟩))) (.fork .three 2 (.leaf ⟨12,12,0⟩) (.fork .six 2 (.fork .five 2 (.fork .three 5 (.fork .nine 1 (.fork .four 2 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨11,11,0⟩)) (.leaf ⟨63,63,0⟩))) (.fork .four 3 (.fork .ten 1 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.leaf ⟨66,66,0⟩) (.leaf ⟨21,21,0⟩))) (.leaf ⟨61,61,0⟩))) (.leaf ⟨15,15,0⟩)) (.fork .nine 1 (.leaf ⟨63,63,0⟩) (.fork .ten 1 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.leaf ⟨21,21,0⟩) (.leaf ⟨59,59,0⟩))))) (.fork .nine 1 (.leaf ⟨58,58,0⟩) (.fork .three 3 (.leaf ⟨12,12,0⟩) (.leaf ⟨61,61,0⟩)))))) (.fork .eight 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨61,61,0⟩))) (.leaf ⟨61,61,0⟩))) (.leaf ⟨61,61,0⟩)))) (.leaf ⟨61,61,0⟩))) (.leaf ⟨61,61,0⟩))]

theorem passes108 : screen (selection refs108) case108 trees108 := by decide +kernel

#print axioms passes108

def case109 : Point := ⟨⟨true,true⟩,⟨6,7⟩,0⟩
def refs109 : List ℕ := [
  17,57,58,59,99,104,105,106,110,111,115,120,121,125,127,129,134,139,140,141,
  142,146,235,251,270,344,347,353,356,358,359,363,364,365,366,367,369,371,373,374,
  375,376,377,379,380,382,383,393,394,420,439,441,444,445,446,448,449,452,453,454,
  458,459,461,465,469]
def trees109 : List Tree := [
  .leaf ⟨10,10,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨26,26,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .six 3 (.fork .one 2 (.leaf ⟨15,15,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨42,42,0⟩) (.fork .five 1 (.leaf ⟨51,51,0⟩) (.fork .one 3 (.leaf ⟨64,64,0⟩) (.fork .four 3 (.fork .six 2 (.fork .three 4 (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .six 1 (.fork .two 3 (.leaf ⟨50,50,0⟩) (.leaf ⟨18,18,0⟩)) (.fork .three 2 (.leaf ⟨45,45,0⟩) (.leaf ⟨46,46,0⟩))) (.leaf ⟨46,46,0⟩)) (.leaf ⟨23,23,0⟩)) (.leaf ⟨45,45,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨55,55,0⟩)) (.leaf ⟨56,56,0⟩))))) (.leaf ⟨56,56,0⟩)) (.leaf ⟨56,56,0⟩)) (.fork .one 4 (.leaf ⟨64,64,0⟩) (.fork .three 4 (.fork .two 4 (.fork .four 2 (.leaf ⟨19,19,0⟩) (.fork .eight 1 (.fork .two 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨56,56,0⟩)) (.leaf ⟨60,60,0⟩))) (.leaf ⟨61,61,0⟩)) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨22,22,0⟩))) (.leaf ⟨44,44,0⟩)))) (.leaf ⟨24,24,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .seven 0 (.leaf ⟨49,49,0⟩) (.fork .eight 2 (.fork .four 1 (.leaf ⟨28,28,0⟩) (.fork .five 1 (.leaf ⟨52,29,37⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .one 4 (.leaf ⟨62,62,0⟩) (.fork .four 3 (.fork .eight 0 (.leaf ⟨49,49,0⟩) (.fork .three 4 (.fork .six 2 (.fork .two 5 (.fork .six 1 (.fork .four 2 (.leaf ⟨30,30,0⟩) (.leaf ⟨54,54,0⟩)) (.fork .one 5 (.leaf ⟨62,62,0⟩) (.fork .four 2 (.leaf ⟨20,20,0⟩) (.fork .three 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨12,12,0⟩))))) (.leaf ⟨33,33,0⟩)) (.leaf ⟨12,12,0⟩)) (.leaf ⟨12,12,0⟩))) (.leaf ⟨58,58,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨32,32,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .five 2 (.fork .three 3 (.fork .one 4 (.leaf ⟨16,16,0⟩) (.fork .two 4 (.fork .three 2 (.leaf ⟨34,34,0⟩) (.fork .two 3 (.fork .four 2 (.leaf ⟨53,53,0⟩) (.leaf ⟨31,31,0⟩)) (.leaf ⟨57,57,0⟩))) (.leaf ⟨34,34,0⟩))) (.leaf ⟨57,57,0⟩)) (.leaf ⟨58,58,0⟩)) (.fork .six 2 (.fork .four 3 (.fork .three 2 (.leaf ⟨35,35,0⟩) (.fork .two 5 (.fork .five 2 (.fork .nine 1 (.fork .two 3 (.leaf ⟨63,63,0⟩) (.leaf ⟨17,17,0⟩)) (.fork .two 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨36,36,0⟩))) (.fork .two 3 (.leaf ⟨11,11,0⟩) (.leaf ⟨47,47,0⟩))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨21,21,0⟩)) (.leaf ⟨21,21,0⟩))) (.fork .two 3 (.leaf ⟨11,11,0⟩) (.leaf ⟨47,47,0⟩))) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩)) (.leaf ⟨21,21,0⟩)))) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩),
  .fork .nine 0 (.leaf ⟨40,40,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨59,59,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨37,37,0⟩) (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.fork .three 2 (.leaf ⟨48,48,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .one 5 (.leaf ⟨8,8,0⟩) (.fork .three 4 (.fork .two 4 (.fork .six 2 (.fork .four 2 (.leaf ⟨9,9,0⟩) (.fork .four 3 (.fork .two 3 (.leaf ⟨6,6,0⟩) (.leaf ⟨39,39,0⟩)) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨9,9,0⟩))) (.fork .four 3 (.fork .ten 1 (.leaf ⟨25,25,0⟩) (.leaf ⟨41,41,0⟩)) (.leaf ⟨43,43,0⟩))) (.fork .eight 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨43,43,0⟩))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩))) (.leaf ⟨43,43,0⟩))]

theorem passes109 : screen (selection refs109) case109 trees109 := by decide +kernel

#print axioms passes109

def case110 : Point := ⟨⟨true,true⟩,⟨6,8⟩,0⟩
def refs110 : List ℕ := [
  0,17,49,57,58,59,99,104,125,139,142,146,235,270,344,347,351,352,356,358,
  364,365,367,369,371,374,375,376,377,379,393,394,420,441,444,452,453,458,459,461]
def trees110 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fork .five 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .two 2 (.fork .six 1 (.leaf ⟨2,2,0⟩) (.leaf ⟨17,17,0⟩)) (.fork .six 3 (.fork .three 5 (.fork .eight 0 (.leaf ⟨28,28,0⟩) (.fork .two 3 (.fork .six 1 (.leaf ⟨16,16,0⟩) (.leaf ⟨37,37,0⟩)) (.fork .three 4 (.fork .three 3 (.leaf ⟨38,38,0⟩) (.fork .six 1 (.leaf ⟨16,16,0⟩) (.leaf ⟨38,38,0⟩))) (.leaf ⟨13,13,0⟩)))) (.leaf ⟨13,13,0⟩)) (.leaf ⟨12,12,0⟩))))) (.leaf ⟨13,13,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨32,32,0⟩) (.fork .four 1 (.leaf ⟨18,18,0⟩) (.fork .five 1 (.leaf ⟨34,19,39⟩) (.fork .six 3 (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .one 5 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.fork .four 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨21,21,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨20,20,0⟩) (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .eight 1 (.leaf ⟨36,36,0⟩) (.fork .five 2 (.fork .two 4 (.fork .nine 1 (.leaf ⟨9,9,0⟩) (.fork .two 3 (.leaf ⟨8,8,0⟩) (.leaf ⟨23,23,0⟩))) (.leaf ⟨30,30,0⟩)) (.leaf ⟨30,30,0⟩))))) (.leaf ⟨11,11,0⟩))) (.leaf ⟨11,11,0⟩)) (.leaf ⟨11,11,0⟩)) (.leaf ⟨11,11,0⟩))))) (.leaf ⟨30,30,0⟩),
  .fork .nine 0 (.leaf ⟨26,26,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨24,24,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨31,31,0⟩) (.fork .eight 1 (.leaf ⟨25,25,0⟩) (.fork .ten 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩))]

theorem passes110 : screen (selection refs110) case110 trees110 := by decide +kernel

#print axioms passes110

def case111 : Point := ⟨⟨true,true⟩,⟨6,9⟩,0⟩
def refs111 : List ℕ := [
  0,57,58,59,99,104,130,146,251,270,347,353,358,364,365,371,375,379,381,393,
  394,420,441,444,452,453]
def trees111 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .four 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨22,22,0⟩)) (.fork .two 5 (.fork .seven 1 (.leaf ⟨8,8,0⟩) (.fork .two 3 (.leaf ⟨11,11,0⟩) (.leaf ⟨9,9,0⟩))) (.fork .three 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨9,9,0⟩)))) (.leaf ⟨9,9,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨21,21,0⟩) (.fork .five 1 (.leaf ⟨23,12,39⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨13,13,0⟩) (.fork .four 4 (.fork .seven 1 (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨25,25,0⟩)) (.fork .eight 1 (.leaf ⟨24,24,0⟩) (.fork .two 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨19,19,0⟩)))) (.leaf ⟨19,19,0⟩))) (.leaf ⟨19,19,0⟩)))) (.leaf ⟨7,7,0⟩),
  .fork .nine 0 (.leaf ⟨16,16,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨15,15,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 2 (.fork .three 2 (.leaf ⟨20,20,0⟩) (.fork .nine 1 (.leaf ⟨18,18,0⟩) (.leaf ⟨17,17,0⟩))) (.leaf ⟨17,17,0⟩))) (.leaf ⟨17,17,0⟩))) (.leaf ⟨17,17,0⟩))]

theorem passes111 : screen (selection refs111) case111 trees111 := by decide +kernel

#print axioms passes111

def case113 : Point := ⟨⟨true,true⟩,⟨7,7⟩,0⟩
def refs113 : List ℕ := [
  17,57,58,59,99,101,104,105,106,110,111,112,113,115,120,121,129,134,135,139,
  140,141,142,145,146,235,251,270,344,347,353,356,358,359,363,365,366,371,373,374,
  375,376,377,379,380,382,383,394,420,441,444,446,448,449,452,453,454,458,459,461,
  465,469]
def trees113 : List Tree := [
  .leaf ⟨13,13,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨29,29,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .six 3 (.fork .one 2 (.leaf ⟨16,16,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨42,42,0⟩) (.fork .five 1 (.leaf ⟨49,49,0⟩) (.fork .one 3 (.leaf ⟨61,61,0⟩) (.fork .four 3 (.fork .six 2 (.fork .three 4 (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .six 1 (.fork .two 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨20,20,0⟩)) (.fork .three 2 (.leaf ⟨45,45,0⟩) (.leaf ⟨46,46,0⟩))) (.leaf ⟨46,46,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨45,45,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨52,52,0⟩)) (.leaf ⟨53,53,0⟩))))) (.leaf ⟨53,53,0⟩)) (.leaf ⟨53,53,0⟩)) (.fork .one 4 (.leaf ⟨61,61,0⟩) (.fork .three 4 (.fork .two 4 (.fork .four 2 (.leaf ⟨21,21,0⟩) (.fork .eight 1 (.fork .two 3 (.leaf ⟨30,30,0⟩) (.leaf ⟨53,53,0⟩)) (.leaf ⟨57,57,0⟩))) (.leaf ⟨58,58,0⟩)) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨44,44,0⟩)))) (.leaf ⟨27,27,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨48,48,0⟩) (.fork .four 1 (.leaf ⟨31,31,0⟩) (.fork .five 1 (.leaf ⟨50,32,37⟩) (.fork .six 3 (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .one 4 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.fork .eight 0 (.leaf ⟨48,48,0⟩) (.fork .three 4 (.fork .six 2 (.fork .two 5 (.fork .six 1 (.fork .four 2 (.leaf ⟨33,33,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .one 5 (.leaf ⟨59,59,0⟩) (.fork .four 2 (.leaf ⟨22,22,0⟩) (.fork .three 3 (.leaf ⟨35,35,0⟩) (.leaf ⟨15,15,0⟩))))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨15,15,0⟩))) (.leaf ⟨55,55,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨14,14,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .five 2 (.fork .three 3 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.fork .four 2 (.leaf ⟨18,18,0⟩) (.fork .two 3 (.leaf ⟨34,34,0⟩) (.leaf ⟨36,36,0⟩)))) (.leaf ⟨54,54,0⟩)) (.leaf ⟨55,55,0⟩)) (.fork .five 2 (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .nine 1 (.fork .two 3 (.leaf ⟨60,60,0⟩) (.leaf ⟨19,19,0⟩)) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨24,24,0⟩))))) (.leaf ⟨24,24,0⟩),
  .fork .nine 0 (.leaf ⟨40,40,0⟩) (.fork .eight 2 (.fork .five 1 (.leaf ⟨56,56,0⟩) (.fork .five 4 (.fork .six 1 (.leaf ⟨37,37,0⟩) (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨8,8,0⟩) (.fork .three 2 (.leaf ⟨47,47,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .one 5 (.leaf ⟨9,9,0⟩) (.fork .three 4 (.fork .two 4 (.fork .six 2 (.fork .four 2 (.leaf ⟨10,10,0⟩) (.fork .four 3 (.fork .two 3 (.leaf ⟨7,7,0⟩) (.leaf ⟨39,39,0⟩)) (.leaf ⟨11,11,0⟩))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨10,10,0⟩))) (.fork .four 3 (.fork .ten 1 (.leaf ⟨28,28,0⟩) (.leaf ⟨41,41,0⟩)) (.leaf ⟨43,43,0⟩))) (.fork .eight 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨43,43,0⟩))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩))) (.leaf ⟨43,43,0⟩))]

theorem passes113 : screen (selection refs113) case113 trees113 := by decide +kernel

#print axioms passes113

end Erdos151.Cap21.Limit.Sorted
