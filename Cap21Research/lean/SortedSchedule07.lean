import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case40 : Point := ⟨⟨true,false⟩,⟨3,6⟩,7⟩
def refs40 : List ℕ := [
  17,34,35,37,38,222,225,226,227,229,230,232,233,235,236,238,239,240,241,242,
  243,244,245,246,247,248,249,250,259,260,261,262,263,264,265,266,267,268,269,270,
  272,276,277,280,282,283,284,285,468,469]
def trees40 : List Tree := [
  .fork .three 1 (.leaf ⟨28,28,0⟩) (.leaf ⟨29,29,0⟩),
  .fork .two 4 (.fork .four 3 (.fork .three 1 (.leaf ⟨30,30,0⟩) (.fork .four 1 (.leaf ⟨31,31,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .five 2 (.fork .zero 4 (.leaf ⟨43,43,0⟩) (.fork .two 3 (.fork .one 4 (.leaf ⟨22,22,0⟩) (.fork .five 0 (.leaf ⟨44,44,0⟩) (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.fork .six 0 (.fork .five 1 (.fork .neg 5 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.leaf ⟨33,34,37⟩) (.leaf ⟨23,23,0⟩)))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .five 1 (.fork .neg 5 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.leaf ⟨33,34,37⟩) (.leaf ⟨23,23,0⟩)))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩)))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .eight 0 (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.leaf ⟨33,34,37⟩) (.leaf ⟨23,23,0⟩)))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.leaf ⟨33,34,37⟩) (.leaf ⟨23,23,0⟩)))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))))) (.fork .four 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))))) (.leaf ⟨10,10,0⟩))) (.leaf ⟨35,35,0⟩))))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨10,10,0⟩),
  .fork .four 1 (.leaf ⟨36,36,0⟩) (.leaf ⟨24,24,0⟩),
  .fork .four 1 (.leaf ⟨15,15,0⟩) (.leaf ⟨25,25,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .one 2 (.leaf ⟨49,49,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨6,6,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨0,0,0⟩) (.fork .three 4 (.fork .four 3 (.fork .three 2 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.fork .two 4 (.fork .four 2 (.leaf ⟨26,26,0⟩) (.leaf ⟨42,42,0⟩)) (.leaf ⟨26,26,0⟩)))) (.leaf ⟨1,1,0⟩)) (.leaf ⟨2,2,0⟩))) (.fork .one 3 (.leaf ⟨49,49,0⟩) (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨0,0,0⟩) (.fork .three 4 (.fork .four 3 (.fork .two 4 (.fork .four 2 (.fork .three 2 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.leaf ⟨26,26,0⟩))) (.leaf ⟨42,42,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨1,1,0⟩)) (.leaf ⟨2,2,0⟩))) (.fork .four 1 (.leaf ⟨16,16,0⟩) (.fork .six 1 (.fork .one 4 (.leaf ⟨12,12,0⟩) (.fork .five 1 (.fork .two 4 (.fork .four 2 (.fork .three 3 (.fork .nine 0 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.leaf ⟨37,37,0⟩) (.leaf ⟨6,6,0⟩)) (.leaf ⟨6,6,0⟩)) (.fork .one 5 (.leaf ⟨12,12,0⟩) (.leaf ⟨16,16,0⟩))) (.fork .ten 0 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.leaf ⟨37,37,0⟩) (.leaf ⟨6,6,0⟩)) (.leaf ⟨6,6,0⟩)) (.fork .one 5 (.leaf ⟨12,12,0⟩) (.leaf ⟨16,16,0⟩))) (.fork .three 2 (.fork .two 2 (.fork .one 5 (.leaf ⟨37,37,0⟩) (.leaf ⟨6,6,0⟩)) (.leaf ⟨6,6,0⟩)) (.fork .one 5 (.leaf ⟨12,12,0⟩) (.leaf ⟨16,16,0⟩))))) (.leaf ⟨16,16,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .one 5 (.leaf ⟨12,12,0⟩) (.fork .three 4 (.fork .two 5 (.fork .four 3 (.fork .three 2 (.leaf ⟨11,11,0⟩) (.fork .four 2 (.leaf ⟨41,41,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.fork .three 3 (.leaf ⟨48,48,0⟩) (.fork .two 4 (.leaf ⟨42,42,0⟩) (.leaf ⟨2,2,0⟩)))))) (.leaf ⟨42,42,0⟩)) (.leaf ⟨48,48,0⟩)) (.leaf ⟨39,39,0⟩))))) (.fork .three 4 (.fork .four 3 (.fork .two 4 (.fork .four 2 (.fork .three 2 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.leaf ⟨42,42,0⟩) (.leaf ⟨26,26,0⟩))) (.leaf ⟨42,42,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨1,1,0⟩)) (.leaf ⟨2,2,0⟩))))) (.leaf ⟨39,39,0⟩)))) (.fork .three 3 (.fork .one 5 (.leaf ⟨49,49,0⟩) (.fork .two 3 (.fork .five 2 (.fork .three 2 (.leaf ⟨18,18,0⟩) (.fork .four 2 (.leaf ⟨17,17,0⟩) (.fork .eight 1 (.leaf ⟨45,46,37⟩) (.leaf ⟨47,47,0⟩)))) (.leaf ⟨7,7,0⟩)) (.leaf ⟨18,18,0⟩))) (.leaf ⟨39,39,0⟩))) (.leaf ⟨13,13,0⟩))) (.leaf ⟨39,39,0⟩)) (.leaf ⟨13,13,0⟩)))) (.leaf ⟨13,13,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨20,20,0⟩) (.fork .five 1 (.leaf ⟨8,8,0⟩) (.fork .six 1 (.leaf ⟨19,19,0⟩) (.fork .seven 1 (.leaf ⟨20,20,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨40,40,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨5,5,0⟩) (.leaf ⟨21,21,0⟩)) (.leaf ⟨27,27,0⟩))) (.leaf ⟨14,14,0⟩)))))) (.leaf ⟨14,14,0⟩)]

theorem passes40 : screen (selection refs40) case40 trees40 := by decide +kernel

#print axioms passes40

def case41 : Point := ⟨⟨true,false⟩,⟨3,7⟩,1⟩
def refs41 : List ℕ := [
  0,17,34,35,37,54,222,225,226,230,232,233,235,236,238,239,241,242,243,244,
  245,246,247,248,249,250,251,261,262,266,267,268,269,270,271,272,273,276,279,280,
  285,469,471,472,477,478,482]
def trees41 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 4 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨27,27,0⟩) (.fork .four 1 (.leaf ⟨28,28,0⟩) (.fork .one 3 (.leaf ⟨4,4,0⟩) (.fork .one 4 (.leaf ⟨20,20,0⟩) (.fork .two 2 (.fork .five 1 (.fork .zero 5 (.leaf ⟨39,39,0⟩) (.fork .one 5 (.leaf ⟨20,20,0⟩) (.leaf ⟨21,21,0⟩))) (.leaf ⟨29,29,0⟩)) (.leaf ⟨21,21,0⟩)))))) (.leaf ⟨29,29,0⟩)) (.leaf ⟨21,21,0⟩)) (.leaf ⟨9,9,0⟩),
  .fork .four 1 (.leaf ⟨30,30,0⟩) (.leaf ⟨22,22,0⟩),
  .fork .four 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨23,23,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨41,41,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨10,10,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨26,26,0⟩) (.fork .three 4 (.leaf ⟨24,24,0⟩) (.leaf ⟨3,3,0⟩)))) (.fork .one 3 (.leaf ⟨41,41,0⟩) (.fork .three 4 (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨26,26,0⟩) (.leaf ⟨24,24,0⟩))) (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fork .six 1 (.fork .one 4 (.leaf ⟨11,11,0⟩) (.fork .five 1 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.leaf ⟨31,31,0⟩) (.leaf ⟨45,45,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨15,15,0⟩)) (.leaf ⟨32,32,0⟩)) (.leaf ⟨32,32,0⟩)) (.fork .three 2 (.leaf ⟨10,10,0⟩) (.fork .one 5 (.leaf ⟨11,11,0⟩) (.fork .two 5 (.fork .four 2 (.leaf ⟨37,37,0⟩) (.leaf ⟨26,26,0⟩)) (.leaf ⟨33,33,0⟩)))))) (.fork .two 5 (.leaf ⟨26,26,0⟩) (.leaf ⟨24,24,0⟩))))) (.leaf ⟨2,2,0⟩)) (.leaf ⟨33,33,0⟩)))) (.fork .three 3 (.fork .one 5 (.leaf ⟨41,41,0⟩) (.fork .two 4 (.fork .five 2 (.fork .two 2 (.leaf ⟨8,8,0⟩) (.fork .four 2 (.leaf ⟨42,42,0⟩) (.fork .two 3 (.fork .eight 1 (.leaf ⟨46,43,37⟩) (.leaf ⟨40,40,0⟩)) (.leaf ⟨38,38,0⟩)))) (.leaf ⟨38,38,0⟩)) (.leaf ⟨16,16,0⟩))) (.leaf ⟨33,33,0⟩))) (.leaf ⟨12,12,0⟩))) (.leaf ⟨33,33,0⟩)) (.leaf ⟨12,12,0⟩)))) (.leaf ⟨12,12,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨18,18,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨5,5,0⟩) (.fork .four 5 (.fork .three 5 (.fork .seven 1 (.fork .eight 0 (.leaf ⟨18,18,0⟩) (.fork .six 2 (.fork .five 3 (.fork .six 1 (.fork .two 2 (.fork .five 1 (.leaf ⟨34,34,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨17,17,0⟩)) (.fork .two 5 (.leaf ⟨36,36,0⟩) (.fork .three 2 (.leaf ⟨19,19,0⟩) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨18,18,0⟩)) (.leaf ⟨18,18,0⟩))) (.fork .four 2 (.leaf ⟨35,35,0⟩) (.fork .three 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨6,6,0⟩) (.leaf ⟨44,44,0⟩)) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨13,13,0⟩))) (.leaf ⟨13,13,0⟩))) (.leaf ⟨13,13,0⟩)]

theorem passes41 : screen (selection refs41) case41 trees41 := by decide +kernel

#print axioms passes41

def case42 : Point := ⟨⟨true,false⟩,⟨3,8⟩,0⟩
def refs42 : List ℕ := [
  0,17,34,37,39,222,225,230,235,236,238,241,242,243,245,246,247,248,249,250,
  251,261,262,266,269,270,272,276,469]
def trees42 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 4 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨21,21,0⟩) (.fork .four 1 (.leaf ⟨22,22,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .one 4 (.leaf ⟨14,14,0⟩) (.leaf ⟨15,15,0⟩))))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨15,15,0⟩)) (.leaf ⟨7,7,0⟩),
  .fork .four 0 (.leaf ⟨4,4,0⟩) (.leaf ⟨16,16,0⟩),
  .fork .four 0 (.leaf ⟨10,10,0⟩) (.leaf ⟨17,17,0⟩),
  .fork .five 3 (.fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨28,28,0⟩) (.fork .three 1 (.leaf ⟨6,6,0⟩) (.fork .three 5 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨20,20,0⟩) (.fork .three 3 (.leaf ⟨2,2,0⟩) (.leaf ⟨25,25,0⟩)))) (.fork .one 3 (.leaf ⟨28,28,0⟩) (.fork .three 4 (.fork .four 1 (.leaf ⟨27,27,0⟩) (.fork .five 1 (.leaf ⟨24,24,0⟩) (.fork .two 5 (.leaf ⟨20,20,0⟩) (.leaf ⟨18,18,0⟩)))) (.leaf ⟨25,25,0⟩)))) (.fork .two 3 (.fork .three 2 (.leaf ⟨11,11,0⟩) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩))))) (.leaf ⟨8,8,0⟩)) (.leaf ⟨25,25,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨13,13,0⟩) (.fork .six 1 (.leaf ⟨12,12,0⟩) (.fork .seven 1 (.leaf ⟨13,13,0⟩) (.fork .four 3 (.fork .two 3 (.fork .four 2 (.leaf ⟨26,26,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨9,9,0⟩))))) (.leaf ⟨9,9,0⟩)]

theorem passes42 : screen (selection refs42) case42 trees42 := by decide +kernel

#print axioms passes42

def case43 : Point := ⟨⟨true,false⟩,⟨3,9⟩,0⟩
def refs43 : List ℕ := [
  0,17,37,226,228,230,235,236,242,243,246,247,248,249,250,251,270,469,479]
def trees43 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .two 2 (.fork .four 1 (.leaf ⟨4,4,0⟩) (.fork .one 2 (.leaf ⟨2,2,0⟩) (.leaf ⟨10,10,0⟩))) (.leaf ⟨10,10,0⟩)) (.leaf ⟨5,5,0⟩),
  .leaf ⟨11,11,0⟩,
  .leaf ⟨12,12,0⟩,
  .fork .five 3 (.fork .three 4 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 3 (.leaf ⟨17,17,0⟩) (.fork .seven 2 (.fork .two 2 (.fork .six 1 (.leaf ⟨15,15,0⟩) (.leaf ⟨3,3,0⟩)) (.fork .seven 1 (.fork .two 4 (.fork .four 1 (.leaf ⟨13,13,0⟩) (.leaf ⟨15,15,0⟩)) (.fork .three 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩))) (.leaf ⟨6,6,0⟩)))) (.leaf ⟨16,16,0⟩)) (.leaf ⟨16,16,0⟩),
  .fork .six 1 (.leaf ⟨8,8,0⟩) (.fork .seven 2 (.fork .seven 1 (.leaf ⟨9,9,0⟩) (.fork .three 3 (.leaf ⟨18,18,0⟩) (.fork .three 5 (.leaf ⟨14,14,0⟩) (.leaf ⟨7,7,0⟩)))) (.leaf ⟨7,7,0⟩))]

theorem passes43 : screen (selection refs43) case43 trees43 := by decide +kernel

#print axioms passes43

def case44 : Point := ⟨⟨true,false⟩,⟨4,4⟩,17⟩
def refs44 : List ℕ := [
  1,17,32,33,34,35,36,37,38,39,40,43,45,50,51,221,222,223,226,227,
  228,229,232,233,234,235,236,238,239,240,241,243,244,252,253,254,255,256,257,258,
  269,272,469]
def trees44 : List Tree := [
  .fork .three 1 (.fringe 1 ⟨12,12,0⟩ ⟨0,0,0⟩) (.leaf ⟨33,33,0⟩),
  .fork .two 3 (.fork .four 1 (.leaf ⟨20,20,0⟩) (.fork .one 4 (.leaf ⟨7,7,0⟩) (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨34,35,37⟩) (.leaf ⟨21,21,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨36,36,0⟩)) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨8,8,0⟩),
  .fork .two 2 (.fork .four 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨37,37,0⟩)) (.leaf ⟨10,10,0⟩),
  .fork .two 3 (.fork .four 1 (.leaf ⟨27,27,0⟩) (.fork .three 2 (.leaf ⟨38,38,0⟩) (.leaf ⟨39,39,0⟩))) (.leaf ⟨11,11,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨22,22,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .three 4 (.fork .six 2 (.fork .one 2 (.leaf ⟨13,13,0⟩) (.fork .five 3 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .two 3 (.fork .one 5 (.leaf ⟨13,13,0⟩) (.fork .three 2 (.leaf ⟨22,22,0⟩) (.leaf ⟨29,29,0⟩))) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨22,22,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .six 1 (.fork .one 4 (.leaf ⟨23,23,0⟩) (.fork .four 1 (.leaf ⟨28,28,0⟩) (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .one 5 (.leaf ⟨23,23,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨28,28,0⟩) (.fork .two 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨40,40,0⟩))) (.fork .two 5 (.fork .four 2 (.leaf ⟨2,2,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨4,4,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩))))))) (.fork .three 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨22,22,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))))) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)) (.fork .one 4 (.leaf ⟨42,42,0⟩) (.fork .four 3 (.fork .three 3 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨30,30,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨18,18,0⟩)) (.leaf ⟨30,30,0⟩))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨31,31,0⟩) (.fork .five 1 (.leaf ⟨19,19,0⟩) (.fork .seven 1 (.leaf ⟨31,31,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨41,41,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨16,16,0⟩) (.leaf ⟨32,32,0⟩)) (.leaf ⟨6,6,0⟩))) (.leaf ⟨26,26,0⟩))))) (.leaf ⟨26,26,0⟩)]

theorem passes44 : screen (selection refs44) case44 trees44 := by decide +kernel

#print axioms passes44

end Erdos151.Cap21.Limit.Sorted
