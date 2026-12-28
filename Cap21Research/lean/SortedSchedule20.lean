import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case114 : Point := ⟨⟨true,true⟩,⟨7,8⟩,0⟩
def refs114 : List ℕ := [
  0,17,49,57,58,59,99,104,106,120,139,140,142,145,146,235,270,344,347,352,
  356,358,365,371,373,374,375,376,377,378,379,394,420,441,444,449,452,453,458,459,
  461,463,464]
def trees114 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨18,18,0⟩) (.fork .five 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨33,33,0⟩)) (.fork .two 2 (.fork .six 1 (.leaf ⟨2,2,0⟩) (.leaf ⟨19,19,0⟩)) (.fork .six 3 (.fork .three 5 (.fork .eight 0 (.leaf ⟨28,28,0⟩) (.fork .two 3 (.fork .six 1 (.leaf ⟨11,11,0⟩) (.leaf ⟨38,38,0⟩)) (.fork .three 4 (.fork .three 3 (.leaf ⟨39,39,0⟩) (.fork .seven 1 (.leaf ⟨35,35,0⟩) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩)))) (.leaf ⟨16,16,0⟩)) (.leaf ⟨15,15,0⟩))))) (.leaf ⟨16,16,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨32,32,0⟩) (.fork .four 1 (.leaf ⟨20,20,0⟩) (.fork .five 1 (.leaf ⟨34,21,39⟩) (.fork .four 4 (.fork .six 3 (.fork .seven 1 (.fork .one 4 (.leaf ⟨29,29,0⟩) (.fork .three 3 (.fork .two 3 (.fork .one 5 (.leaf ⟨40,40,0⟩) (.fork .four 2 (.leaf ⟨12,12,0⟩) (.leaf ⟨41,42,37⟩))) (.leaf ⟨22,22,0⟩)) (.leaf ⟨36,36,0⟩))) (.fork .five 3 (.fork .two 2 (.leaf ⟨9,9,0⟩) (.fork .three 5 (.fork .eight 1 (.fork .two 3 (.leaf ⟨41,42,37⟩) (.leaf ⟨37,37,0⟩)) (.fork .five 2 (.fork .three 2 (.leaf ⟨13,13,0⟩) (.fork .nine 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩))) (.leaf ⟨14,14,0⟩)) (.leaf ⟨14,14,0⟩))))) (.leaf ⟨14,14,0⟩),
  .fork .nine 0 (.leaf ⟨26,26,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨23,23,0⟩) (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨8,8,0⟩) (.fork .three 2 (.leaf ⟨31,31,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .three 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨25,25,0⟩)) (.fork .four 3 (.fork .ten 1 (.leaf ⟨17,17,0⟩) (.leaf ⟨27,27,0⟩)) (.leaf ⟨30,30,0⟩))) (.leaf ⟨30,30,0⟩)))) (.leaf ⟨30,30,0⟩)))) (.leaf ⟨30,30,0⟩))]

theorem passes114 : screen (selection refs114) case114 trees114 := by decide +kernel

#print axioms passes114

def case115 : Point := ⟨⟨true,true⟩,⟨7,9⟩,0⟩
def refs115 : List ℕ := [
  0,57,58,59,99,104,130,136,139,146,251,270,344,347,358,366,371,375,379,381,
  394,420,441,444,452,453,458,465]
def trees115 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .four 1 (.leaf ⟨13,13,0⟩) (.leaf ⟨22,22,0⟩)) (.fork .two 5 (.fork .seven 1 (.leaf ⟨10,10,0⟩) (.fork .two 3 (.leaf ⟨26,26,0⟩) (.leaf ⟨11,11,0⟩))) (.fork .three 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨11,11,0⟩)))) (.leaf ⟨11,11,0⟩),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨21,21,0⟩) (.fork .five 1 (.leaf ⟨23,14,38⟩) (.fork .five 3 (.fork .nine 1 (.fork .four 4 (.fork .three 4 (.fork .eight 1 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨15,15,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨25,25,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨9,9,0⟩)) (.leaf ⟨9,9,0⟩)) (.leaf ⟨9,9,0⟩)))) (.leaf ⟨9,9,0⟩),
  .fork .nine 0 (.leaf ⟨17,17,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨16,16,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 2 (.fork .three 2 (.leaf ⟨20,20,0⟩) (.fork .nine 1 (.fork .three 3 (.leaf ⟨12,12,0⟩) (.leaf ⟨19,19,0⟩)) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩))]

theorem passes115 : screen (selection refs115) case115 trees115 := by decide +kernel

#print axioms passes115

def case117 : Point := ⟨⟨true,true⟩,⟨8,8⟩,0⟩
def refs117 : List ℕ := [
  0,17,49,57,58,59,99,104,106,109,126,139,140,142,144,145,146,235,270,344,
  347,352,356,358,360,365,371,373,374,375,377,378,379,420,441,444,449,452,458,459,
  461,463,464,465]
def trees117 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .four 1 (.leaf ⟨20,20,0⟩) (.fork .five 1 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨34,34,0⟩)) (.fork .two 2 (.fork .six 1 (.leaf ⟨2,2,0⟩) (.leaf ⟨21,21,0⟩)) (.fork .six 3 (.fork .three 5 (.fork .eight 0 (.leaf ⟨30,30,0⟩) (.fork .two 3 (.fork .six 1 (.leaf ⟨12,12,0⟩) (.leaf ⟨38,38,0⟩)) (.fork .three 4 (.fork .three 3 (.leaf ⟨39,39,0⟩) (.fork .seven 1 (.leaf ⟨36,36,0⟩) (.leaf ⟨18,18,0⟩))) (.leaf ⟨18,18,0⟩)))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨17,17,0⟩))))) (.leaf ⟨18,18,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨33,33,0⟩) (.fork .five 3 (.fork .nine 1 (.fork .four 1 (.leaf ⟨22,22,0⟩) (.fork .five 1 (.leaf ⟨35,23,39⟩) (.fork .four 4 (.fork .three 4 (.fork .one 2 (.leaf ⟨24,24,0⟩) (.fork .seven 1 (.fork .one 4 (.leaf ⟨31,31,0⟩) (.fork .three 3 (.fork .two 3 (.fork .one 5 (.leaf ⟨40,40,0⟩) (.fork .four 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨41,42,37⟩))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨37,37,0⟩))) (.fork .five 2 (.fork .three 3 (.fork .eight 1 (.fork .two 3 (.leaf ⟨41,14,37⟩) (.leaf ⟨15,15,0⟩)) (.leaf ⟨43,43,0⟩)) (.leaf ⟨11,11,0⟩)) (.leaf ⟨16,16,0⟩)))) (.leaf ⟨11,11,0⟩)) (.leaf ⟨16,16,0⟩)))) (.leaf ⟨16,16,0⟩)) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩),
  .fork .nine 0 (.leaf ⟨29,29,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨26,26,0⟩) (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .five 3 (.fork .two 2 (.leaf ⟨8,8,0⟩) (.fork .three 2 (.leaf ⟨9,9,0⟩) (.fork .four 4 (.fork .eight 1 (.fork .three 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨28,28,0⟩)) (.fork .four 3 (.fork .ten 1 (.leaf ⟨19,19,0⟩) (.leaf ⟨10,10,0⟩)) (.leaf ⟨32,32,0⟩))) (.leaf ⟨32,32,0⟩)))) (.leaf ⟨32,32,0⟩)))) (.leaf ⟨32,32,0⟩))]

theorem passes117 : screen (selection refs117) case117 trees117 := by decide +kernel

#print axioms passes117

def case118 : Point := ⟨⟨true,true⟩,⟨8,9⟩,0⟩
def refs118 : List ℕ := [
  0,17,57,58,59,99,104,126,139,146,251,270,344,358,359,360,371,374,375,377,
  379,394,420,441,444,452,453,458,459,463,464,465]
def trees118 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .seven 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨23,23,0⟩)) (.fork .two 4 (.fork .eight 1 (.fork .eight 0 (.leaf ⟨19,19,0⟩) (.fork .six 1 (.leaf ⟨10,10,0⟩) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩)) (.fork .three 4 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨28,28,0⟩)) (.leaf ⟨11,11,0⟩)))) (.leaf ⟨11,11,0⟩),
  .leaf ⟨5,5,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨22,22,0⟩) (.fork .six 2 (.fork .five 1 (.leaf ⟨24,13,38⟩) (.fork .nine 1 (.fork .five 3 (.fork .one 2 (.leaf ⟨15,15,0⟩) (.fork .four 4 (.fork .three 4 (.fork .eight 1 (.fork .four 2 (.fork .six 1 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.leaf ⟨29,30,37⟩) (.leaf ⟨25,25,0⟩))) (.leaf ⟨26,26,0⟩)) (.leaf ⟨31,31,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨9,9,0⟩))) (.leaf ⟨9,9,0⟩)) (.leaf ⟨9,9,0⟩))) (.leaf ⟨9,9,0⟩))) (.leaf ⟨9,9,0⟩),
  .fork .nine 0 (.leaf ⟨18,18,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨16,16,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨6,6,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨21,21,0⟩) (.fork .eight 1 (.leaf ⟨17,17,0⟩) (.fork .ten 1 (.leaf ⟨12,12,0⟩) (.leaf ⟨7,7,0⟩)))) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩))) (.leaf ⟨20,20,0⟩))]

theorem passes118 : screen (selection refs118) case118 trees118 := by decide +kernel

#print axioms passes118

def case119 : Point := ⟨⟨true,true⟩,⟨8,10⟩,0⟩
def refs119 : List ℕ := [
  0,57,58,59,99,104,130,139,146,270,285,344,347,358,360,375,377,379,381,394,
  420,441,444,448,449,463,464,465]
def trees119 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .eight 1 (.fork .five 2 (.fork .four 1 (.leaf ⟨12,12,0⟩) (.fork .five 1 (.leaf ⟨21,21,0⟩) (.fork .four 2 (.fork .eight 0 (.leaf ⟨16,16,0⟩) (.fork .two 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨23,23,0⟩))) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨24,24,0⟩)) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨9,9,0⟩)),
  .leaf ⟨4,4,0⟩,
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨20,20,0⟩) (.fork .six 2 (.fork .five 1 (.leaf ⟨22,13,41⟩) (.fork .nine 1 (.fork .one 3 (.leaf ⟨14,14,0⟩) (.fork .five 3 (.fork .four 4 (.fork .three 3 (.fork .two 3 (.fork .seven 1 (.leaf ⟨25,26,38⟩) (.leaf ⟨27,27,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩),
  .fork .nine 0 (.leaf ⟨15,15,0⟩) (.fork .seven 2 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 2 (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .nine 1 (.fork .three 3 (.leaf ⟨11,11,0⟩) (.leaf ⟨18,18,0⟩)) (.leaf ⟨17,17,0⟩))) (.leaf ⟨17,17,0⟩))) (.leaf ⟨17,17,0⟩))]

theorem passes119 : screen (selection refs119) case119 trees119 := by decide +kernel

#print axioms passes119

end Erdos151.Cap21.Limit.Sorted
