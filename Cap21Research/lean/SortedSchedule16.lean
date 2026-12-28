import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case92 : Point := ⟨⟨true,true⟩,⟨3,6⟩,0⟩
def refs92 : List ℕ := [
  17,35,57,58,59,99,104,106,115,120,121,129,142,146,232,235,270,341,344,347,
  350,351,353,354,355,356,358,359,363,364,365,366,367,368,369,370,371,373,374,375,
  376,377,378,379,380,382,383,388,393,394,420,439,444,446,449,452,453,458,459,461,
  465,469]
def trees92 : List Tree := [
  .leaf ⟨8,8,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨19,19,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .four 4 (.fork .eight 0 (.leaf ⟨41,41,0⟩) (.fork .six 2 (.fork .one 2 (.leaf ⟨11,11,0⟩) (.fork .three 5 (.fork .six 1 (.fork .two 3 (.fork .four 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨51,51,0⟩)) (.leaf ⟨21,21,0⟩)) (.fork .two 4 (.fork .three 2 (.leaf ⟨14,14,0⟩) (.leaf ⟨46,46,0⟩)) (.leaf ⟨45,45,0⟩))) (.leaf ⟨1,1,0⟩))) (.leaf ⟨54,54,0⟩))) (.leaf ⟨54,54,0⟩)) (.leaf ⟨54,54,0⟩)) (.fork .one 4 (.leaf ⟨61,61,0⟩) (.fork .three 4 (.fork .two 4 (.fork .six 2 (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .eight 0 (.leaf ⟨41,41,0⟩) (.fork .five 2 (.fork .four 2 (.leaf ⟨24,24,0⟩) (.fork .eight 1 (.fork .two 3 (.leaf ⟨22,22,0⟩) (.leaf ⟨54,54,0⟩)) (.leaf ⟨57,57,0⟩))) (.leaf ⟨57,57,0⟩)))) (.leaf ⟨57,57,0⟩)) (.leaf ⟨58,58,0⟩)) (.leaf ⟨16,16,0⟩)))) (.leaf ⟨15,15,0⟩))) (.leaf ⟨44,44,0⟩))) (.leaf ⟨15,15,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨50,50,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨25,25,0⟩) (.fork .seven 3 (.fork .four 5 (.fork .seven 1 (.fork .one 4 (.leaf ⟨59,59,0⟩) (.fork .eight 0 (.leaf ⟨50,50,0⟩) (.fork .six 2 (.fork .five 3 (.fork .four 4 (.fork .three 4 (.fork .six 1 (.fork .four 2 (.leaf ⟨27,27,0⟩) (.fork .two 4 (.fork .five 1 (.leaf ⟨52,26,39⟩) (.leaf ⟨53,53,0⟩)) (.leaf ⟨47,47,0⟩))) (.fork .one 5 (.leaf ⟨42,42,0⟩) (.fork .two 4 (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨30,30,0⟩) (.leaf ⟨12,12,0⟩)) (.leaf ⟨30,30,0⟩)) (.leaf ⟨10,10,0⟩)) (.leaf ⟨30,30,0⟩)))) (.leaf ⟨55,55,0⟩)) (.leaf ⟨56,56,0⟩)) (.leaf ⟨10,10,0⟩)) (.leaf ⟨10,10,0⟩)))) (.fork .five 3 (.fork .two 2 (.leaf ⟨29,29,0⟩) (.fork .four 4 (.fork .seven 2 (.fork .eight 1 (.fork .three 3 (.fork .five 2 (.fork .three 2 (.leaf ⟨31,31,0⟩) (.fork .four 2 (.leaf ⟨17,17,0⟩) (.fork .two 3 (.leaf ⟨28,28,0⟩) (.leaf ⟨31,31,0⟩)))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨55,55,0⟩)) (.fork .four 3 (.fork .two 4 (.fork .five 2 (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .two 3 (.leaf ⟨29,29,0⟩) (.fork .nine 0 (.fork .three 3 (.leaf ⟨60,60,0⟩) (.leaf ⟨33,33,0⟩)) (.leaf ⟨34,34,0⟩)))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨34,34,0⟩)) (.leaf ⟨48,48,0⟩))) (.fork .two 3 (.leaf ⟨9,9,0⟩) (.leaf ⟨48,48,0⟩))) (.leaf ⟨48,48,0⟩))) (.leaf ⟨48,48,0⟩))) (.leaf ⟨48,48,0⟩)) (.leaf ⟨13,13,0⟩))) (.leaf ⟨48,48,0⟩))) (.leaf ⟨48,48,0⟩),
  .fork .nine 0 (.leaf ⟨39,39,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨36,36,0⟩) (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.fork .three 2 (.leaf ⟨49,49,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .three 3 (.leaf ⟨37,37,0⟩) (.leaf ⟨38,38,0⟩)) (.fork .four 3 (.fork .ten 1 (.leaf ⟨18,18,0⟩) (.leaf ⟨40,40,0⟩)) (.leaf ⟨43,43,0⟩))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩)))) (.leaf ⟨43,43,0⟩))]

theorem passes92 : screen (selection refs92) case92 trees92 := by decide +kernel

#print axioms passes92

def case93 : Point := ⟨⟨true,true⟩,⟨3,7⟩,0⟩
def refs93 : List ℕ := [
  0,17,57,58,59,99,104,235,270,344,347,351,352,353,354,355,356,358,359,362,
  364,365,368,369,371,375,376,377,378,379,393,394,420,441,444,449,452,458,459,462,
  463,464,465]
def trees93 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨10,10,0⟩) (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .five 1 (.fork .two 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .two 2 (.leaf ⟨12,12,0⟩) (.fork .six 3 (.fork .three 5 (.fork .eight 0 (.leaf ⟨27,27,0⟩) (.fork .three 4 (.fork .six 2 (.fork .six 1 (.leaf ⟨11,11,0⟩) (.fork .two 4 (.fork .eight 1 (.fork .four 2 (.fork .three 2 (.leaf ⟨14,14,0⟩) (.leaf ⟨15,15,0⟩)) (.fork .two 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨35,35,0⟩))) (.leaf ⟨37,37,0⟩)) (.leaf ⟨38,38,0⟩))) (.leaf ⟨38,38,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨7,7,0⟩)))))) (.leaf ⟨8,8,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨32,32,0⟩) (.fork .five 3 (.fork .four 1 (.leaf ⟨16,16,0⟩) (.fork .five 1 (.leaf ⟨34,17,38⟩) (.fork .four 4 (.fork .seven 1 (.fork .one 5 (.leaf ⟨28,28,0⟩) (.fork .three 3 (.fork .two 3 (.fork .six 1 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)) (.leaf ⟨21,21,0⟩)) (.leaf ⟨36,36,0⟩))) (.fork .four 3 (.fork .two 2 (.leaf ⟨20,20,0⟩) (.fork .nine 1 (.fork .one 4 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.fork .two 3 (.fork .eight 1 (.leaf ⟨40,41,37⟩) (.leaf ⟨42,42,0⟩)) (.leaf ⟨42,42,0⟩)) (.leaf ⟨22,22,0⟩))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨30,30,0⟩))) (.leaf ⟨30,30,0⟩)))) (.leaf ⟨30,30,0⟩))) (.leaf ⟨30,30,0⟩),
  .fork .nine 0 (.leaf ⟨25,25,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨24,24,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨31,31,0⟩) (.fork .ten 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨26,26,0⟩))) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩))]

theorem passes93 : screen (selection refs93) case93 trees93 := by decide +kernel

#print axioms passes93

def case94 : Point := ⟨⟨true,true⟩,⟨3,8⟩,0⟩
def refs94 : List ℕ := [
  0,17,57,58,59,99,116,139,251,270,341,344,347,353,358,360,364,366,369,371,
  375,376,377,379,393,394,420,441,444,447,449,453,465]
def trees94 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .four 2 (.leaf ⟨12,12,0⟩) (.leaf ⟨27,27,0⟩)) (.fork .two 3 (.fork .seven 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨13,13,0⟩)) (.fork .seven 1 (.fork .three 2 (.leaf ⟨6,6,0⟩) (.fork .seven 0 (.fork .two 5 (.leaf ⟨22,22,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨30,30,0⟩))) (.leaf ⟨9,9,0⟩)))) (.leaf ⟨9,9,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨26,26,0⟩) (.fork .five 1 (.leaf ⟨28,14,38⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨16,16,0⟩) (.fork .four 4 (.fork .nine 1 (.fork .one 3 (.leaf ⟨15,15,0⟩) (.fork .three 5 (.fork .eight 1 (.fork .four 2 (.fork .three 2 (.leaf ⟨17,17,0⟩) (.leaf ⟨10,10,0⟩)) (.leaf ⟨31,31,0⟩)) (.leaf ⟨32,32,0⟩)) (.leaf ⟨7,7,0⟩))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨24,24,0⟩))) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨24,24,0⟩),
  .fork .nine 0 (.leaf ⟨20,20,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨19,19,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨25,25,0⟩) (.fork .nine 1 (.fork .three 3 (.leaf ⟨29,29,0⟩) (.leaf ⟨11,11,0⟩)) (.leaf ⟨21,21,0⟩))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩))]

theorem passes94 : screen (selection refs94) case94 trees94 := by decide +kernel

#print axioms passes94

def case95 : Point := ⟨⟨true,true⟩,⟨3,9⟩,0⟩
def refs95 : List ℕ := [
  0,17,57,58,59,99,251,270,344,347,358,363,368,369,371,375,379,381,393,420,
  439,441,444,452,458]
def trees95 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .five 3 (.fork .two 3 (.fork .six 1 (.fork .four 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨20,20,0⟩)) (.leaf ⟨24,24,0⟩)) (.fork .seven 1 (.fork .three 0 (.leaf ⟨1,1,0⟩) (.fork .five 1 (.leaf ⟨21,21,0⟩) (.fork .two 5 (.leaf ⟨6,6,0⟩) (.leaf ⟨7,7,0⟩)))) (.leaf ⟨7,7,0⟩))) (.leaf ⟨7,7,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .five 3 (.fork .seven 0 (.leaf ⟨19,19,0⟩) (.fork .five 1 (.leaf ⟨22,10,40⟩) (.fork .four 3 (.fork .nine 1 (.fork .eight 1 (.fork .two 2 (.leaf ⟨11,11,0⟩) (.leaf ⟨23,23,0⟩)) (.leaf ⟨12,12,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨18,18,0⟩)))) (.leaf ⟨18,18,0⟩),
  .fork .nine 0 (.leaf ⟨15,15,0⟩) (.fork .five 2 (.fork .six 1 (.leaf ⟨14,14,0⟩) (.fork .eight 1 (.fork .three 2 (.leaf ⟨8,8,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩))]

theorem passes95 : screen (selection refs95) case95 trees95 := by decide +kernel

#print axioms passes95

def case96 : Point := ⟨⟨true,true⟩,⟨4,4⟩,6⟩
def refs96 : List ℕ := [
  17,35,57,58,59,98,99,100,101,102,104,105,106,107,108,109,110,111,114,115,
  116,117,118,119,120,121,123,125,126,129,134,135,139,146,233,235,339,340,341,343,
  344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,363,366,367,
  368,369,370,371,373,375,376,377,378,379,380,381,382,383,384,385,386,387,389,390,
  391,392,393,420,445,449,462,469]
def trees96 : List Tree := [
  .leaf ⟨19,19,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .six 3 (.fork .four 1 (.leaf ⟨43,43,0⟩) (.fork .eight 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .four 5 (.fork .eight 0 (.leaf ⟨67,67,0⟩) (.fork .five 3 (.fork .one 2 (.leaf ⟨29,29,0⟩) (.fork .six 1 (.fork .one 3 (.leaf ⟨34,34,0⟩) (.fork .four 3 (.fork .five 2 (.fork .two 5 (.fork .three 4 (.fork .five 1 (.fork .four 2 (.leaf ⟨43,43,0⟩) (.leaf ⟨44,45,37⟩)) (.fork .four 2 (.leaf ⟨46,46,0⟩) (.fork .one 4 (.leaf ⟨34,34,0⟩) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨36,36,0⟩) (.leaf ⟨20,20,0⟩)) (.leaf ⟨73,73,0⟩)) (.leaf ⟨47,47,0⟩))))) (.leaf ⟨73,73,0⟩)) (.leaf ⟨47,47,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .two 2 (.leaf ⟨48,48,0⟩) (.fork .three 2 (.leaf ⟨20,20,0⟩) (.fork .two 3 (.leaf ⟨73,73,0⟩) (.fork .four 4 (.fork .three 4 (.fork .five 2 (.fork .four 2 (.leaf ⟨72,72,0⟩) (.fork .four 3 (.fork .three 3 (.leaf ⟨20,20,0⟩) (.fork .two 4 (.leaf ⟨73,73,0⟩) (.leaf ⟨1,1,0⟩))) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩)) (.leaf ⟨1,1,0⟩)) (.leaf ⟨70,70,0⟩))))))) (.leaf ⟨76,77,37⟩))) (.leaf ⟨85,85,0⟩)) (.fork .one 3 (.leaf ⟨29,29,0⟩) (.fork .five 3 (.fork .three 2 (.leaf ⟨50,50,0⟩) (.fork .four 4 (.fork .three 4 (.fork .eight 0 (.leaf ⟨67,67,0⟩) (.fork .seven 2 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .five 2 (.fork .four 2 (.leaf ⟨67,67,0⟩) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))) (.leaf ⟨50,50,0⟩)) (.leaf ⟨74,75,37⟩)) (.leaf ⟨76,77,37⟩)) (.fork .six 2 (.fork .four 3 (.fork .three 3 (.fork .one 4 (.leaf ⟨87,87,0⟩) (.fork .two 4 (.fork .five 2 (.fork .nine 1 (.fork .nine 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))))) (.fork .ten 1 (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩)))) (.fork .four 2 (.fork .two 3 (.leaf ⟨48,48,0⟩) (.leaf ⟨51,51,0⟩)) (.fork .two 3 (.leaf ⟨49,49,0⟩) (.leaf ⟨50,50,0⟩))))) (.leaf ⟨50,50,0⟩)) (.leaf ⟨50,50,0⟩))) (.leaf ⟨51,51,0⟩)) (.leaf ⟨70,70,0⟩)) (.leaf ⟨70,70,0⟩))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨21,22,37⟩)) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨35,35,0⟩))) (.leaf ⟨70,70,0⟩))) (.leaf ⟨35,35,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .eight 2 (.fork .seven 0 (.leaf ⟨83,83,0⟩) (.fork .five 4 (.fork .four 1 (.leaf ⟨52,52,0⟩) (.fork .seven 3 (.fork .seven 1 (.fork .eight 0 (.leaf ⟨83,83,0⟩) (.fork .one 3 (.leaf ⟨68,68,0⟩) (.fork .six 2 (.fork .five 3 (.fork .three 5 (.fork .six 1 (.fork .four 3 (.fork .five 2 (.fork .five 1 (.fork .four 2 (.leaf ⟨52,52,0⟩) (.leaf ⟨53,54,37⟩)) (.fork .four 2 (.leaf ⟨55,55,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨37,37,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨23,23,0⟩)))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨23,23,0⟩)) (.fork .three 3 (.fork .two 3 (.fork .one 4 (.leaf ⟨68,68,0⟩) (.fork .four 2 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.fork .three 2 (.leaf ⟨8,8,0⟩) (.fork .one 5 (.leaf ⟨56,56,0⟩) (.leaf ⟨84,84,0⟩)))) (.leaf ⟨7,7,0⟩))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩)))) (.fork .two 2 (.leaf ⟨24,24,0⟩) (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .four 3 (.fork .three 3 (.fork .one 4 (.leaf ⟨30,30,0⟩) (.fork .two 4 (.fork .six 2 (.fork .three 2 (.leaf ⟨58,58,0⟩) (.fork .eight 0 (.fork .one 5 (.leaf ⟨86,86,0⟩) (.fork .four 2 (.leaf ⟨84,84,0⟩) (.fork .two 3 (.leaf ⟨57,57,0⟩) (.leaf ⟨58,58,0⟩)))) (.fork .five 2 (.fork .nine 0 (.fork .one 5 (.leaf ⟨86,86,0⟩) (.fork .four 2 (.leaf ⟨84,84,0⟩) (.fork .two 3 (.leaf ⟨57,57,0⟩) (.leaf ⟨58,58,0⟩)))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨84,84,0⟩) (.fork .one 5 (.leaf ⟨30,30,0⟩) (.leaf ⟨31,31,0⟩))) (.fork .two 3 (.leaf ⟨57,57,0⟩) (.leaf ⟨58,58,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨84,84,0⟩) (.fork .one 5 (.leaf ⟨30,30,0⟩) (.leaf ⟨31,31,0⟩))) (.fork .two 3 (.leaf ⟨57,57,0⟩) (.leaf ⟨58,58,0⟩))))) (.fork .two 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨58,58,0⟩))))) (.leaf ⟨38,38,0⟩)) (.leaf ⟨58,58,0⟩))) (.leaf ⟨78,79,37⟩)) (.leaf ⟨80,81,37⟩)) (.fork .five 3 (.fork .three 2 (.leaf ⟨59,59,0⟩) (.fork .four 4 (.fork .six 2 (.fork .five 2 (.fork .nine 1 (.fork .four 2 (.leaf ⟨60,60,0⟩) (.fork .two 3 (.leaf ⟨24,24,0⟩) (.fork .one 4 (.leaf ⟨86,86,0⟩) (.fork .three 4 (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .four 3 (.leaf ⟨60,60,0⟩) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨82,82,0⟩)))) (.leaf ⟨32,32,0⟩))))) (.fork .two 3 (.leaf ⟨27,27,0⟩) (.fork .four 2 (.leaf ⟨61,61,0⟩) (.fork .three 3 (.leaf ⟨59,59,0⟩) (.fork .two 5 (.fork .ten 1 (.fork .ten 0 (.fork .four 3 (.fork .two 4 (.leaf ⟨27,27,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨82,82,0⟩))) (.fork .four 3 (.fork .two 4 (.leaf ⟨27,27,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨82,82,0⟩)))) (.fork .four 3 (.fork .two 4 (.leaf ⟨27,27,0⟩) (.leaf ⟨61,61,0⟩)) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨82,82,0⟩)))) (.leaf ⟨61,61,0⟩)))))) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨9,9,0⟩)) (.leaf ⟨62,62,0⟩)) (.leaf ⟨82,82,0⟩))) (.fork .two 4 (.leaf ⟨62,62,0⟩) (.leaf ⟨82,82,0⟩))) (.leaf ⟨82,82,0⟩))) (.leaf ⟨82,82,0⟩))) (.fork .eight 1 (.leaf ⟨80,26,37⟩) (.leaf ⟨82,82,0⟩))) (.leaf ⟨82,82,0⟩)))) (.leaf ⟨33,33,0⟩))) (.leaf ⟨82,82,0⟩))) (.leaf ⟨82,82,0⟩),
  .fork .nine 0 (.leaf ⟨65,65,0⟩) (.fork .seven 3 (.fork .five 1 (.leaf ⟨39,39,0⟩) (.fork .nine 2 (.fork .six 1 (.leaf ⟨63,63,0⟩) (.fork .seven 1 (.leaf ⟨10,10,0⟩) (.fork .five 4 (.fork .two 2 (.leaf ⟨12,12,0⟩) (.fork .four 5 (.fork .seven 2 (.fork .eight 1 (.fork .one 4 (.leaf ⟨16,16,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨11,11,0⟩)) (.leaf ⟨64,64,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨71,71,0⟩))) (.fork .three 2 (.leaf ⟨15,15,0⟩) (.fork .six 2 (.fork .five 2 (.fork .three 5 (.fork .nine 1 (.fork .four 2 (.leaf ⟨40,40,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨12,12,0⟩) (.leaf ⟨14,14,0⟩)) (.leaf ⟨71,71,0⟩))) (.fork .four 4 (.fork .ten 1 (.fork .three 3 (.leaf ⟨40,40,0⟩) (.leaf ⟨40,40,0⟩)) (.fork .four 2 (.leaf ⟨28,28,0⟩) (.fork .two 3 (.leaf ⟨12,12,0⟩) (.fork .three 3 (.leaf ⟨15,15,0⟩) (.fork .four 3 (.leaf ⟨28,28,0⟩) (.fork .two 4 (.leaf ⟨41,41,0⟩) (.leaf ⟨42,42,0⟩))))))) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩)) (.fork .nine 1 (.leaf ⟨71,71,0⟩) (.fork .five 3 (.fork .two 3 (.leaf ⟨12,12,0⟩) (.fork .three 3 (.leaf ⟨15,15,0⟩) (.fork .ten 1 (.leaf ⟨40,40,0⟩) (.fork .three 4 (.leaf ⟨42,42,0⟩) (.fork .three 5 (.leaf ⟨42,42,0⟩) (.leaf ⟨18,18,0⟩)))))) (.leaf ⟨69,69,0⟩)))) (.fork .nine 1 (.leaf ⟨65,65,0⟩) (.fork .four 3 (.leaf ⟨28,28,0⟩) (.fork .ten 1 (.leaf ⟨40,40,0⟩) (.fork .three 4 (.leaf ⟨28,28,0⟩) (.leaf ⟨66,66,0⟩)))))))) (.fork .nine 1 (.leaf ⟨65,65,0⟩) (.fork .three 3 (.leaf ⟨15,15,0⟩) (.leaf ⟨69,69,0⟩)))) (.leaf ⟨69,69,0⟩))) (.leaf ⟨69,69,0⟩)))) (.leaf ⟨69,69,0⟩))) (.leaf ⟨69,69,0⟩))]

theorem passes96 : screen (selection refs96) case96 trees96 := by decide +kernel

#print axioms passes96

end Erdos151.Cap21.Limit.Sorted
