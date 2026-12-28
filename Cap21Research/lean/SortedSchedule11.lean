import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case63 : Point := ⟨⟨true,false⟩,⟨7,8⟩,0⟩
def refs63 : List ℕ := [
  0,17,34,37,38,48,49,54,56,225,233,235,236,238,239,242,243,245,246,247,
  248,249,251,261,262,263,264,265,266,267,269,270,272,273,276,278,279,283,284,285,
  467,468,469,471,473,474,475,476,477,478,479,484]
def trees63 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .four 3 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨23,23,0⟩) (.fork .four 1 (.leaf ⟨24,24,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .five 1 (.fork .one 4 (.fork .neg 4 (.leaf ⟨25,25,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨26,27,37⟩)) (.leaf ⟨28,28,0⟩))))) (.leaf ⟨28,28,0⟩)) (.leaf ⟨18,18,0⟩)) (.leaf ⟨4,4,0⟩),
  .fork .four 1 (.leaf ⟨29,29,0⟩) (.leaf ⟨19,19,0⟩),
  .fork .four 1 (.fringe 1 ⟨5,5,0⟩ ⟨13,13,0⟩) (.leaf ⟨20,20,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 5 (.fork .two 1 (.leaf ⟨6,6,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨22,22,0⟩) (.fork .four 3 (.leaf ⟨21,21,0⟩) (.leaf ⟨2,2,0⟩)))) (.fork .three 4 (.fork .one 2 (.leaf ⟨42,42,0⟩) (.fork .three 1 (.leaf ⟨9,9,0⟩) (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨22,22,0⟩) (.fork .three 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨31,31,0⟩)))) (.fork .six 1 (.fork .one 3 (.leaf ⟨10,10,0⟩) (.fork .five 1 (.fork .one 4 (.leaf ⟨35,35,0⟩) (.fork .two 4 (.fork .four 1 (.leaf ⟨14,14,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨40,40,0⟩) (.leaf ⟨49,49,0⟩)) (.leaf ⟨30,30,0⟩))) (.leaf ⟨30,30,0⟩))) (.fork .one 4 (.leaf ⟨10,10,0⟩) (.fork .three 2 (.leaf ⟨41,41,0⟩) (.fork .four 2 (.leaf ⟨34,34,0⟩) (.fork .two 5 (.leaf ⟨22,22,0⟩) (.leaf ⟨31,31,0⟩))))))) (.fork .two 5 (.leaf ⟨22,22,0⟩) (.fork .three 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨31,31,0⟩))))) (.leaf ⟨2,2,0⟩)))) (.leaf ⟨31,31,0⟩))) (.fork .three 3 (.fork .one 5 (.leaf ⟨42,42,0⟩) (.fork .two 4 (.fork .five 2 (.fork .two 2 (.fork .eight 1 (.leaf ⟨37,38,39⟩) (.leaf ⟨39,39,0⟩)) (.fork .four 2 (.leaf ⟨43,43,0⟩) (.fork .two 3 (.leaf ⟨51,38,38⟩) (.leaf ⟨31,31,0⟩)))) (.leaf ⟨36,36,0⟩)) (.leaf ⟨31,31,0⟩))) (.leaf ⟨31,31,0⟩))) (.leaf ⟨11,11,0⟩))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨11,11,0⟩))) (.leaf ⟨31,31,0⟩),
  .fork .six 3 (.fork .seven 0 (.leaf ⟨16,16,0⟩) (.fork .three 1 (.leaf ⟨7,7,0⟩) (.fork .seven 1 (.fork .eight 0 (.leaf ⟨16,16,0⟩) (.fork .six 2 (.fork .five 4 (.fork .six 1 (.fork .five 1 (.fork .one 5 (.leaf ⟨44,44,0⟩) (.fork .four 1 (.leaf ⟨45,45,0⟩) (.leaf ⟨46,46,0⟩))) (.leaf ⟨15,15,0⟩)) (.fork .two 5 (.leaf ⟨33,33,0⟩) (.fork .three 4 (.leaf ⟨48,48,0⟩) (.fork .four 5 (.leaf ⟨8,8,0⟩) (.leaf ⟨12,12,0⟩))))) (.leaf ⟨16,16,0⟩)) (.leaf ⟨16,16,0⟩))) (.fork .four 4 (.fork .three 3 (.fork .six 2 (.fork .three 2 (.leaf ⟨50,50,0⟩) (.fork .four 2 (.leaf ⟨32,32,0⟩) (.fork .two 3 (.leaf ⟨47,47,0⟩) (.leaf ⟨48,48,0⟩)))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨12,12,0⟩))))) (.leaf ⟨12,12,0⟩)]

theorem passes63 : screen (selection refs63) case63 trees63 := by decide +kernel

#print axioms passes63

def case64 : Point := ⟨⟨true,false⟩,⟨7,9⟩,0⟩
def refs64 : List ℕ := [
  0,17,37,38,39,54,226,232,233,236,242,243,246,247,248,249,250,251,261,262,
  264,265,266,270,272,273,276,279,469,474,477]
def trees64 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .four 3 (.fork .two 2 (.fork .three 1 (.leaf ⟨18,18,0⟩) (.fork .five 1 (.fork .four 1 (.leaf ⟨19,19,0⟩) (.fork .one 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨20,21,38⟩))) (.leaf ⟨22,22,0⟩))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨3,3,0⟩),
  .fork .three 0 (.leaf ⟨4,4,0⟩) (.leaf ⟨13,13,0⟩),
  .leaf ⟨14,14,0⟩,
  .fork .five 3 (.fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .three 4 (.fork .one 2 (.leaf ⟨28,28,0⟩) (.fork .three 1 (.leaf ⟨7,7,0⟩) (.fork .seven 1 (.fork .two 2 (.fork .four 1 (.fork .one 3 (.leaf ⟨8,8,0⟩) (.leaf ⟨26,26,0⟩)) (.leaf ⟨17,17,0⟩)) (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fork .two 5 (.leaf ⟨17,17,0⟩) (.fork .three 3 (.leaf ⟨15,15,0⟩) (.leaf ⟨23,23,0⟩))))) (.fork .two 3 (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨27,27,0⟩)) (.leaf ⟨23,23,0⟩))))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨23,23,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨11,11,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨5,5,0⟩) (.fork .six 1 (.leaf ⟨10,10,0⟩) (.fork .four 4 (.fork .three 3 (.fork .four 2 (.fork .seven 1 (.fork .one 4 (.leaf ⟨25,25,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨30,30,0⟩)) (.leaf ⟨16,16,0⟩)) (.leaf ⟨9,9,0⟩)))) (.leaf ⟨9,9,0⟩))) (.leaf ⟨9,9,0⟩)]

theorem passes64 : screen (selection refs64) case64 trees64 := by decide +kernel

#print axioms passes64

def case66 : Point := ⟨⟨true,false⟩,⟨8,8⟩,0⟩
def refs66 : List ℕ := [
  0,17,34,37,38,48,49,52,53,54,55,56,225,233,235,236,238,239,242,243,
  245,246,247,248,249,251,261,262,263,264,265,266,267,269,270,273,276,278,279,283,
  285,466,468,469,471,475,476,479,484]
def trees66 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .four 3 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨26,26,0⟩) (.fork .four 1 (.leaf ⟨27,27,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .five 1 (.fork .one 4 (.fork .neg 4 (.leaf ⟨28,28,0⟩) (.leaf ⟨20,20,0⟩)) (.leaf ⟨29,30,37⟩)) (.leaf ⟨31,31,0⟩))))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨21,21,0⟩)) (.leaf ⟨4,4,0⟩),
  .fork .four 1 (.leaf ⟨32,32,0⟩) (.leaf ⟨22,22,0⟩),
  .fork .four 1 (.fringe 1 ⟨5,5,0⟩ ⟨16,16,0⟩) (.leaf ⟨23,23,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 5 (.fork .two 1 (.leaf ⟨6,6,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨25,25,0⟩) (.fork .four 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨2,2,0⟩)))) (.fork .three 4 (.fork .one 2 (.leaf ⟨43,43,0⟩) (.fork .three 1 (.leaf ⟨12,12,0⟩) (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨25,25,0⟩) (.fork .three 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨34,34,0⟩)))) (.fork .six 1 (.fork .one 3 (.leaf ⟨13,13,0⟩) (.fork .five 1 (.fork .three 2 (.fork .two 2 (.fork .one 4 (.leaf ⟨37,37,0⟩) (.fork .four 1 (.leaf ⟨17,17,0⟩) (.fringe 3 ⟨41,41,0⟩ ⟨33,33,0⟩))) (.leaf ⟨42,42,0⟩)) (.fringe 3 ⟨7,7,0⟩ ⟨33,33,0⟩)) (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .three 2 (.leaf ⟨42,42,0⟩) (.fork .four 2 (.leaf ⟨36,36,0⟩) (.fork .two 5 (.leaf ⟨25,25,0⟩) (.leaf ⟨34,34,0⟩))))))) (.fork .two 5 (.leaf ⟨25,25,0⟩) (.fork .three 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨34,34,0⟩))))) (.leaf ⟨2,2,0⟩)))) (.leaf ⟨34,34,0⟩))) (.fork .three 3 (.fork .one 5 (.leaf ⟨43,43,0⟩) (.fork .two 4 (.fork .five 2 (.fork .two 2 (.fork .eight 1 (.leaf ⟨39,8,39⟩) (.leaf ⟨40,40,0⟩)) (.fork .four 2 (.leaf ⟨44,44,0⟩) (.fork .two 3 (.leaf ⟨48,8,38⟩) (.leaf ⟨34,34,0⟩)))) (.leaf ⟨38,38,0⟩)) (.leaf ⟨34,34,0⟩))) (.leaf ⟨34,34,0⟩))) (.leaf ⟨14,14,0⟩))) (.leaf ⟨34,34,0⟩)) (.leaf ⟨14,14,0⟩))) (.leaf ⟨34,34,0⟩),
  .fork .six 3 (.fork .seven 0 (.leaf ⟨19,19,0⟩) (.fork .three 1 (.leaf ⟨9,9,0⟩) (.fork .four 1 (.leaf ⟨10,10,0⟩) (.fork .seven 1 (.fork .eight 0 (.leaf ⟨19,19,0⟩) (.fork .five 1 (.leaf ⟨45,45,0⟩) (.fork .two 5 (.leaf ⟨35,35,0⟩) (.fork .six 1 (.leaf ⟨18,18,0⟩) (.fork .four 4 (.leaf ⟨11,11,0⟩) (.fork .three 5 (.leaf ⟨11,11,0⟩) (.leaf ⟨15,15,0⟩))))))) (.fork .four 4 (.fork .five 2 (.fork .three 2 (.leaf ⟨47,47,0⟩) (.fork .two 3 (.fork .four 2 (.leaf ⟨11,11,0⟩) (.leaf ⟨46,46,0⟩)) (.leaf ⟨11,11,0⟩))) (.leaf ⟨11,11,0⟩)) (.leaf ⟨15,15,0⟩)))))) (.leaf ⟨15,15,0⟩)]

theorem passes66 : screen (selection refs66) case66 trees66 := by decide +kernel

#print axioms passes66

def case67 : Point := ⟨⟨true,false⟩,⟨8,9⟩,0⟩
def refs67 : List ℕ := [
  0,17,34,35,37,38,39,54,55,56,222,226,232,236,238,241,242,243,245,246,
  247,248,249,251,261,262,266,269,270,272,273,276,279,469,475,476,477]
def trees67 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .four 3 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨24,24,0⟩) (.fork .four 1 (.leaf ⟨25,25,0⟩) (.fork .one 3 (.leaf ⟨4,4,0⟩) (.fork .one 4 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩))))) (.leaf ⟨26,26,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨5,5,0⟩),
  .fork .three 0 (.leaf ⟨6,6,0⟩) (.leaf ⟨20,20,0⟩),
  .fork .four 0 (.leaf ⟨14,14,0⟩) (.leaf ⟨21,21,0⟩),
  .fork .five 3 (.fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨33,33,0⟩) (.fork .three 1 (.leaf ⟨12,12,0⟩) (.fork .three 5 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨23,23,0⟩) (.fork .three 3 (.leaf ⟨2,2,0⟩) (.leaf ⟨3,3,0⟩)))) (.fork .one 3 (.leaf ⟨33,33,0⟩) (.fork .three 4 (.fork .four 1 (.leaf ⟨31,31,0⟩) (.fork .two 4 (.fork .five 1 (.leaf ⟨27,27,0⟩) (.leaf ⟨23,23,0⟩)) (.fork .three 3 (.fork .four 2 (.leaf ⟨22,22,0⟩) (.leaf ⟨32,32,0⟩)) (.leaf ⟨28,28,0⟩)))) (.leaf ⟨28,28,0⟩)))) (.fork .two 3 (.fork .one 5 (.leaf ⟨33,33,0⟩) (.fork .three 2 (.fork .two 2 (.leaf ⟨11,11,0⟩) (.leaf ⟨15,15,0⟩)) (.leaf ⟨28,28,0⟩))) (.leaf ⟨28,28,0⟩))) (.leaf ⟨28,28,0⟩))))) (.leaf ⟨28,28,0⟩)) (.leaf ⟨28,28,0⟩),
  .fork .six 3 (.fork .seven 0 (.leaf ⟨17,17,0⟩) (.fork .three 1 (.leaf ⟨7,7,0⟩) (.fork .four 1 (.leaf ⟨8,8,0⟩) (.fork .five 1 (.leaf ⟨34,34,0⟩) (.fork .six 1 (.leaf ⟨16,16,0⟩) (.fork .four 4 (.fork .three 3 (.fork .five 2 (.fork .two 3 (.fork .two 2 (.leaf ⟨10,10,0⟩) (.fork .four 2 (.fork .seven 1 (.leaf ⟨30,30,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨35,35,0⟩))) (.leaf ⟨36,36,0⟩)) (.leaf ⟨9,9,0⟩)) (.leaf ⟨9,9,0⟩)) (.leaf ⟨13,13,0⟩))))))) (.leaf ⟨13,13,0⟩)]

theorem passes67 : screen (selection refs67) case67 trees67 := by decide +kernel

#print axioms passes67

def case69 : Point := ⟨⟨true,false⟩,⟨9,9⟩,0⟩
def refs69 : List ℕ := [
  0,17,34,37,38,39,52,55,56,226,232,236,238,241,242,243,245,246,247,248,
  251,261,262,266,269,270,272,273,276,469,474,475]
def trees69 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .four 3 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨21,21,0⟩) (.fork .four 1 (.leaf ⟨22,22,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .one 4 (.leaf ⟨16,16,0⟩) (.leaf ⟨17,17,0⟩))))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨4,4,0⟩),
  .fork .three 0 (.leaf ⟨5,5,0⟩) (.leaf ⟨18,18,0⟩),
  .fork .four 0 (.leaf ⟨12,12,0⟩) (.leaf ⟨19,19,0⟩),
  .fork .five 3 (.fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨29,29,0⟩) (.fork .three 1 (.leaf ⟨10,10,0⟩) (.fork .four 1 (.fringe 3 ⟨6,6,0⟩ ⟨28,28,0⟩) (.fork .five 1 (.fringe 1 ⟨6,6,0⟩ ⟨24,24,0⟩) (.fork .three 4 (.fork .two 2 (.fork .seven 1 (.leaf ⟨20,20,0⟩) (.leaf ⟨9,9,0⟩)) (.fork .seven 1 (.fork .two 5 (.leaf ⟨20,20,0⟩) (.fork .three 3 (.leaf ⟨2,2,0⟩) (.leaf ⟨25,25,0⟩))) (.fork .two 3 (.fork .three 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩))))))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩),
  .fork .six 3 (.fork .seven 0 (.leaf ⟨15,15,0⟩) (.fork .four 1 (.leaf ⟨7,7,0⟩) (.fork .five 1 (.leaf ⟨31,31,0⟩) (.fork .six 1 (.leaf ⟨14,14,0⟩) (.fork .four 4 (.fork .five 2 (.fork .three 3 (.fork .three 2 (.fork .seven 1 (.fork .one 4 (.leaf ⟨27,27,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨8,8,0⟩)) (.leaf ⟨11,11,0⟩)))))) (.leaf ⟨11,11,0⟩)]

theorem passes69 : screen (selection refs69) case69 trees69 := by decide +kernel

#print axioms passes69

end Erdos151.Cap21.Limit.Sorted
