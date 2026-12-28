import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case76 : Point := ⟨⟨true,true⟩,⟨1,5⟩,0⟩
def refs76 : List ℕ := [
  17,57,58,59,115,174,177,210,216,324,325,326,327,328,329,331,333,335,336,338,
  344,345,347,351,356,364,367,370,375,376,377,393,399,401,403,404,405,412,415,416,
  417,419,420,423,429]
def trees76 : List Tree := [
  .leaf ⟨4,4,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨22,22,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 3 (.fork .one 3 (.leaf ⟨32,32,0⟩) (.fork .four 4 (.fork .eight 0 (.leaf ⟨30,30,0⟩) (.fork .six 2 (.fork .two 2 (.leaf ⟨34,34,0⟩) (.fork .three 2 (.leaf ⟨35,35,0⟩) (.fork .five 1 (.leaf ⟨33,33,0⟩) (.fork .one 4 (.leaf ⟨32,32,0⟩) (.fork .six 1 (.leaf ⟨23,23,0⟩) (.fork .four 3 (.fork .one 5 (.leaf ⟨32,32,0⟩) (.fork .two 4 (.fork .four 2 (.leaf ⟨7,7,0⟩) (.fork .three 3 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.leaf ⟨35,35,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩))) (.leaf ⟨36,36,0⟩))))))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨36,36,0⟩)))) (.leaf ⟨6,6,0⟩),
  .leaf ⟨9,9,0⟩,
  .fork .six 3 (.fork .seven 0 (.leaf ⟨42,42,0⟩) (.fork .eight 2 (.fork .four 1 (.leaf ⟨24,24,0⟩) (.fork .five 4 (.fork .one 2 (.leaf ⟨13,13,0⟩) (.fork .four 5 (.fork .seven 1 (.fork .one 5 (.leaf ⟨10,10,0⟩) (.fork .two 4 (.fork .four 2 (.leaf ⟨11,11,0⟩) (.leaf ⟨14,14,0⟩)) (.leaf ⟨42,42,0⟩))) (.fork .five 3 (.fork .one 3 (.leaf ⟨13,13,0⟩) (.fork .four 4 (.fork .two 2 (.leaf ⟨25,25,0⟩) (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .three 2 (.leaf ⟨26,26,0⟩) (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.fork .two 3 (.leaf ⟨37,37,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨40,40,0⟩)) (.fork .two 4 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨12,12,0⟩) (.fork .three 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨27,27,0⟩))) (.leaf ⟨41,41,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨31,31,0⟩))) (.fork .two 3 (.leaf ⟨12,12,0⟩) (.leaf ⟨31,31,0⟩)))))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨43,43,0⟩),
  .fork .nine 0 (.leaf ⟨28,28,0⟩) (.fork .six 3 (.fork .seven 1 (.leaf ⟨15,15,0⟩) (.fork .eight 2 (.fork .five 3 (.fork .three 2 (.leaf ⟨44,44,0⟩) (.fork .four 4 (.fork .three 5 (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.leaf ⟨16,16,0⟩) (.leaf ⟨17,17,0⟩)) (.fork .nine 1 (.leaf ⟨18,18,0⟩) (.fork .ten 1 (.leaf ⟨20,20,0⟩) (.fork .three 3 (.leaf ⟨29,29,0⟩) (.leaf ⟨29,29,0⟩))))) (.fork .two 3 (.leaf ⟨21,21,0⟩) (.leaf ⟨19,19,0⟩))) (.leaf ⟨19,19,0⟩)) (.leaf ⟨19,19,0⟩))) (.leaf ⟨19,19,0⟩)) (.leaf ⟨19,19,0⟩))) (.leaf ⟨19,19,0⟩))]

theorem passes76 : screen (selection refs76) case76 trees76 := by decide +kernel

#print axioms passes76

def case77 : Point := ⟨⟨true,true⟩,⟨1,6⟩,0⟩
def refs77 : List ℕ := [
  17,57,58,59,115,177,210,214,215,323,324,326,328,331,338,344,347,351,358,364,
  368,369,375,376,377,393,394,399,403,405,414,415,420,444,465]
def trees77 : List Tree := [
  .leaf ⟨4,4,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .five 3 (.fork .four 1 (.leaf ⟨16,16,0⟩) (.fork .seven 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .one 3 (.leaf ⟨27,27,0⟩) (.fork .four 4 (.fork .eight 0 (.leaf ⟨24,24,0⟩) (.fork .six 2 (.fork .three 4 (.fork .two 2 (.leaf ⟨28,28,0⟩) (.fork .six 1 (.leaf ⟨17,17,0⟩) (.fork .one 5 (.leaf ⟨27,27,0⟩) (.fork .four 2 (.leaf ⟨6,6,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨29,29,0⟩)))))) (.leaf ⟨9,9,0⟩)) (.leaf ⟨29,29,0⟩))) (.leaf ⟨5,5,0⟩)))) (.leaf ⟨5,5,0⟩))) (.leaf ⟨29,29,0⟩),
  .leaf ⟨10,10,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨32,32,0⟩) (.fork .five 3 (.fork .four 1 (.leaf ⟨11,11,0⟩) (.fork .one 3 (.leaf ⟨12,12,0⟩) (.fork .five 1 (.leaf ⟨33,18,37⟩) (.fork .six 1 (.leaf ⟨30,30,0⟩) (.fork .four 4 (.fork .two 2 (.leaf ⟨19,19,0⟩) (.fork .seven 1 (.leaf ⟨32,32,0⟩) (.fork .one 4 (.leaf ⟨12,12,0⟩) (.fork .four 3 (.fork .nine 1 (.fork .three 3 (.fork .eight 1 (.leaf ⟨31,31,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨20,20,0⟩)) (.leaf ⟨21,21,0⟩)) (.leaf ⟨25,25,0⟩))))) (.leaf ⟨25,25,0⟩)))))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩),
  .fork .nine 0 (.leaf ⟨22,22,0⟩) (.fork .seven 2 (.fork .seven 1 (.leaf ⟨13,13,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨26,26,0⟩) (.fork .ten 1 (.leaf ⟨15,15,0⟩) (.leaf ⟨23,23,0⟩))) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩))]

theorem passes77 : screen (selection refs77) case77 trees77 := by decide +kernel

#print axioms passes77

def case78 : Point := ⟨⟨true,true⟩,⟨1,7⟩,0⟩
def refs78 : List ℕ := [
  0,17,57,58,59,174,177,211,216,324,326,327,328,331,338,347,364,375,376,377,
  379,393,399,404,405,407,414,420,449]
def trees78 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 2 (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fork .five 3 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 3 (.leaf ⟨22,22,0⟩) (.fork .five 1 (.leaf ⟨7,7,0⟩) (.fork .one 4 (.leaf ⟨22,22,0⟩) (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .four 4 (.fork .three 4 (.fork .eight 0 (.leaf ⟨19,19,0⟩) (.fork .four 2 (.leaf ⟨8,8,0⟩) (.fork .seven 1 (.fork .two 3 (.leaf ⟨5,5,0⟩) (.leaf ⟨28,28,0⟩)) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨6,6,0⟩))))))) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩),
  .leaf ⟨9,9,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨27,27,0⟩) (.fork .five 3 (.fork .four 1 (.leaf ⟨10,10,0⟩) (.fork .one 3 (.leaf ⟨12,12,0⟩) (.fork .five 1 (.leaf ⟨25,25,0⟩) (.fork .six 1 (.leaf ⟨26,26,0⟩) (.fork .seven 1 (.leaf ⟨27,27,0⟩) (.fork .five 2 (.fork .one 4 (.leaf ⟨12,12,0⟩) (.fork .two 4 (.fork .four 2 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.leaf ⟨16,16,0⟩) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩))))))) (.leaf ⟨21,21,0⟩))) (.leaf ⟨21,21,0⟩),
  .fork .nine 0 (.leaf ⟨17,17,0⟩) (.fork .seven 2 (.fork .seven 1 (.leaf ⟨13,13,0⟩) (.fork .five 2 (.fork .nine 1 (.leaf ⟨17,17,0⟩) (.fork .three 2 (.leaf ⟨18,18,0⟩) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩))) (.leaf ⟨14,14,0⟩))]

theorem passes78 : screen (selection refs78) case78 trees78 := by decide +kernel

#print axioms passes78

def case79 : Point := ⟨⟨true,true⟩,⟨1,8⟩,0⟩
def refs79 : List ℕ := [
  0,57,58,59,136,165,214,270,324,331,347,359,377,379,381,393,399,405,409,415,
  420,441,449,453,459]
def trees79 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .six 2 (.fork .five 1 (.fork .two 3 (.leaf ⟨10,10,0⟩) (.leaf ⟨21,21,0⟩)) (.fork .eight 1 (.fork .three 3 (.fork .one 4 (.leaf ⟨16,16,0⟩) (.fork .eight 0 (.leaf ⟨12,12,0⟩) (.fork .two 2 (.leaf ⟨5,5,0⟩) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨22,22,0⟩)) (.fork .two 3 (.leaf ⟨6,6,0⟩) (.leaf ⟨7,7,0⟩)))) (.leaf ⟨17,17,0⟩),
  .leaf ⟨8,8,0⟩,
  .fork .eight 1 (.fork .five 2 (.fork .seven 0 (.leaf ⟨20,20,0⟩) (.fork .one 4 (.leaf ⟨18,18,0⟩) (.fork .three 3 (.fork .six 1 (.leaf ⟨11,11,0⟩) (.fork .two 2 (.leaf ⟨4,4,0⟩) (.leaf ⟨19,19,0⟩))) (.leaf ⟨23,23,0⟩)))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨15,15,0⟩),
  .fork .seven 1 (.leaf ⟨9,9,0⟩) (.fork .nine 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨13,13,0⟩))]

theorem passes79 : screen (selection refs79) case79 trees79 := by decide +kernel

#print axioms passes79

def case81 : Point := ⟨⟨true,true⟩,⟨2,2⟩,11⟩
def refs81 : List ℕ := [
  17,35,57,58,59,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,
  113,114,115,116,117,118,119,120,121,124,125,126,132,136,232,233,235,288,297,339,
  340,341,343,344,345,346,347,348,349,350,351,352,353,354,356,357,358,359,366,367,
  368,369,375,377,378,379,380,381,383,386,387,391,392,393,420,445,462,469]
def trees81 : List Tree := [
  .leaf ⟨22,22,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨46,46,0⟩) (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .six 3 (.fork .one 2 (.leaf ⟨37,37,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .four 5 (.fork .eight 0 (.leaf ⟨63,63,0⟩) (.fork .five 3 (.fork .four 4 (.fork .three 5 (.fork .six 1 (.fork .one 3 (.leaf ⟨35,35,0⟩) (.fork .five 2 (.fork .four 3 (.fork .two 5 (.fork .three 4 (.fork .five 1 (.fork .four 2 (.leaf ⟨46,46,0⟩) (.leaf ⟨47,48,38⟩)) (.fork .four 2 (.leaf ⟨49,49,0⟩) (.fork .one 4 (.leaf ⟨35,35,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨23,23,0⟩)) (.leaf ⟨5,5,0⟩))))) (.leaf ⟨68,68,0⟩)) (.leaf ⟨50,50,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .three 2 (.leaf ⟨34,34,0⟩) (.fork .two 3 (.leaf ⟨68,68,0⟩) (.fork .three 3 (.leaf ⟨23,23,0⟩) (.fork .two 5 (.leaf ⟨68,68,0⟩) (.leaf ⟨1,1,0⟩)))))) (.leaf ⟨1,1,0⟩)) (.leaf ⟨69,70,38⟩)) (.leaf ⟨66,66,0⟩))) (.leaf ⟨69,70,40⟩)) (.fork .one 3 (.leaf ⟨77,77,0⟩) (.fork .five 3 (.fork .three 2 (.leaf ⟨53,53,0⟩) (.fork .four 4 (.fork .three 4 (.fork .eight 0 (.leaf ⟨63,63,0⟩) (.fork .six 2 (.fork .four 3 (.fork .three 3 (.fork .five 2 (.fork .two 4 (.fork .eight 1 (.fork .four 2 (.leaf ⟨63,63,0⟩) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .nine 1 (.fork .nine 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))))) (.fork .ten 1 (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩)))) (.fork .four 2 (.fork .two 3 (.leaf ⟨51,51,0⟩) (.leaf ⟨24,25,38⟩)) (.fork .two 3 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,53,0⟩)))))) (.leaf ⟨53,53,0⟩)) (.leaf ⟨53,53,0⟩)) (.leaf ⟨24,25,38⟩)) (.leaf ⟨66,66,0⟩)) (.leaf ⟨66,66,0⟩))) (.leaf ⟨24,25,39⟩)) (.leaf ⟨36,36,0⟩))) (.leaf ⟨36,36,0⟩)))) (.leaf ⟨36,36,0⟩))) (.leaf ⟨36,36,0⟩)))) (.leaf ⟨66,66,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨74,74,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨38,38,0⟩) (.fork .seven 3 (.fork .seven 1 (.fork .eight 0 (.leaf ⟨74,74,0⟩) (.fork .one 3 (.leaf ⟨64,64,0⟩) (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .three 5 (.fork .six 1 (.fork .five 2 (.fork .four 3 (.fork .five 1 (.fork .four 2 (.leaf ⟨54,54,0⟩) (.leaf ⟨55,56,38⟩)) (.fork .four 2 (.leaf ⟨57,57,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨40,40,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨26,26,0⟩)))) (.leaf ⟨26,26,0⟩)) (.leaf ⟨26,26,0⟩)) (.fork .one 5 (.leaf ⟨64,64,0⟩) (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨75,75,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨28,28,0⟩)))) (.leaf ⟨28,28,0⟩)) (.leaf ⟨28,28,0⟩)) (.leaf ⟨28,28,0⟩)) (.leaf ⟨28,28,0⟩)))) (.fork .two 2 (.leaf ⟨27,27,0⟩) (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .five 2 (.fork .three 2 (.leaf ⟨58,58,0⟩) (.fork .one 3 (.leaf ⟨32,32,0⟩) (.fork .two 4 (.fork .eight 0 (.fork .one 5 (.leaf ⟨76,76,0⟩) (.fork .four 2 (.leaf ⟨75,75,0⟩) (.fork .two 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨58,58,0⟩)))) (.fork .nine 0 (.fork .one 5 (.leaf ⟨76,76,0⟩) (.fork .four 2 (.leaf ⟨75,75,0⟩) (.fork .two 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨58,58,0⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .one 4 (.leaf ⟨32,32,0⟩) (.fork .two 3 (.leaf ⟨75,75,0⟩) (.leaf ⟨41,41,0⟩))) (.fork .two 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨58,58,0⟩))) (.fork .four 2 (.fork .one 4 (.leaf ⟨32,32,0⟩) (.fork .two 3 (.leaf ⟨75,75,0⟩) (.leaf ⟨41,41,0⟩))) (.fork .two 3 (.leaf ⟨33,33,0⟩) (.leaf ⟨58,58,0⟩)))))) (.leaf ⟨58,58,0⟩)))) (.leaf ⟨58,58,0⟩)) (.leaf ⟨41,41,0⟩)) (.leaf ⟨71,72,38⟩)) (.fork .five 3 (.fork .three 2 (.leaf ⟨9,9,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨60,60,0⟩) (.fork .two 3 (.leaf ⟨27,27,0⟩) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.leaf ⟨29,29,0⟩) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩)))))) (.fork .two 3 (.leaf ⟨30,30,0⟩) (.fork .three 5 (.fork .ten 1 (.fork .ten 0 (.fork .four 2 (.fork .two 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 5 (.fork .four 3 (.fork .two 4 (.leaf ⟨30,30,0⟩) (.fork .three 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩))) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩)))) (.fork .four 2 (.fork .two 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 5 (.fork .four 3 (.fork .two 4 (.leaf ⟨30,30,0⟩) (.fork .three 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩))) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))))) (.fork .four 2 (.fork .two 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 5 (.fork .four 3 (.fork .two 4 (.leaf ⟨30,30,0⟩) (.fork .three 4 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩))) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))))) (.leaf ⟨61,61,0⟩)))) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨9,9,0⟩)) (.leaf ⟨10,10,0⟩)) (.leaf ⟨73,73,0⟩))) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))) (.fork .four 3 (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 4 (.leaf ⟨10,10,0⟩) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩)))) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩))) (.leaf ⟨73,73,0⟩),
  .fork .nine 0 (.leaf ⟨62,62,0⟩) (.fork .seven 3 (.fork .five 1 (.leaf ⟨42,42,0⟩) (.fork .seven 1 (.leaf ⟨11,11,0⟩) (.fork .five 4 (.fork .two 2 (.leaf ⟨13,13,0⟩) (.fork .three 2 (.leaf ⟨16,16,0⟩) (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨17,17,0⟩) (.fork .six 2 (.fork .four 2 (.leaf ⟨18,18,0⟩) (.fork .five 3 (.fork .four 4 (.fork .three 4 (.fork .two 3 (.leaf ⟨12,12,0⟩) (.fork .three 3 (.leaf ⟨14,14,0⟩) (.fork .one 5 (.leaf ⟨17,17,0⟩) (.fork .five 2 (.fork .four 3 (.leaf ⟨18,18,0⟩) (.fork .two 4 (.leaf ⟨19,19,0⟩) (.leaf ⟨20,20,0⟩))) (.leaf ⟨18,18,0⟩))))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨67,67,0⟩)) (.leaf ⟨67,67,0⟩))) (.leaf ⟨62,62,0⟩))) (.fork .four 5 (.fork .six 2 (.fork .five 2 (.fork .four 4 (.fork .three 5 (.fork .nine 1 (.fork .four 2 (.leaf ⟨43,43,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨15,15,0⟩)) (.leaf ⟨43,43,0⟩)) (.leaf ⟨67,67,0⟩))) (.fork .ten 1 (.fork .three 3 (.leaf ⟨43,43,0⟩) (.leaf ⟨43,43,0⟩)) (.fork .four 2 (.leaf ⟨31,31,0⟩) (.fork .two 3 (.leaf ⟨13,13,0⟩) (.fork .three 3 (.leaf ⟨16,16,0⟩) (.fork .four 3 (.leaf ⟨31,31,0⟩) (.fork .two 4 (.leaf ⟨44,44,0⟩) (.leaf ⟨45,45,0⟩)))))))) (.leaf ⟨21,21,0⟩)) (.leaf ⟨21,21,0⟩)) (.fork .two 3 (.leaf ⟨13,13,0⟩) (.fork .five 3 (.fork .nine 1 (.fork .three 3 (.leaf ⟨15,15,0⟩) (.leaf ⟨67,67,0⟩)) (.fork .three 3 (.leaf ⟨16,16,0⟩) (.fork .ten 1 (.leaf ⟨43,43,0⟩) (.fork .four 3 (.leaf ⟨31,31,0⟩) (.fork .three 4 (.leaf ⟨45,45,0⟩) (.fork .two 5 (.leaf ⟨45,45,0⟩) (.leaf ⟨21,21,0⟩))))))) (.fork .ten 1 (.leaf ⟨43,43,0⟩) (.fork .three 4 (.leaf ⟨31,31,0⟩) (.leaf ⟨65,65,0⟩)))))) (.fork .nine 1 (.leaf ⟨62,62,0⟩) (.fork .four 3 (.leaf ⟨31,31,0⟩) (.fork .ten 1 (.leaf ⟨43,43,0⟩) (.fork .four 4 (.leaf ⟨31,31,0⟩) (.leaf ⟨65,65,0⟩)))))) (.leaf ⟨21,21,0⟩))) (.fork .nine 1 (.leaf ⟨62,62,0⟩) (.fork .four 3 (.leaf ⟨31,31,0⟩) (.leaf ⟨65,65,0⟩)))))) (.leaf ⟨65,65,0⟩)))) (.leaf ⟨65,65,0⟩))]

theorem passes81 : screen (selection refs81) case81 trees81 := by decide +kernel

#print axioms passes81

end Erdos151.Cap21.Limit.Sorted
