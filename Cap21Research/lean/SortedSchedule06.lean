import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case34 : Point := ⟨⟨true,false⟩,⟨2,7⟩,0⟩
def refs34 : List ℕ := [
  0,17,35,37,222,225,226,227,230,233,235,236,238,239,241,242,243,244,245,246,
  247,248,249,250,251,261,262,266,267,268,269,270,272,276,279,280,283,284,285,469,
  471]
def trees34 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 4 (.fork .two 3 (.fork .five 2 (.fork .three 1 (.leaf ⟨25,25,0⟩) (.fork .four 1 (.leaf ⟨26,26,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .one 4 (.leaf ⟨18,18,0⟩) (.fork .two 2 (.fork .five 1 (.fork .zero 5 (.leaf ⟨35,35,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩))) (.leaf ⟨27,27,0⟩)) (.leaf ⟨19,19,0⟩)))))) (.leaf ⟨27,27,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨8,8,0⟩),
  .fork .four 1 (.leaf ⟨28,28,0⟩) (.leaf ⟨20,20,0⟩),
  .fork .four 1 (.leaf ⟨12,12,0⟩) (.leaf ⟨21,21,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨39,39,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨5,5,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨24,24,0⟩) (.fork .three 4 (.leaf ⟨22,22,0⟩) (.leaf ⟨2,2,0⟩)))) (.fork .one 3 (.leaf ⟨39,39,0⟩) (.fork .three 4 (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .two 5 (.leaf ⟨24,24,0⟩) (.leaf ⟨22,22,0⟩))) (.fork .four 1 (.leaf ⟨13,13,0⟩) (.fork .six 1 (.fork .one 4 (.leaf ⟨9,9,0⟩) (.fork .five 1 (.fork .two 3 (.fork .four 2 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.leaf ⟨29,29,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨30,30,0⟩)) (.leaf ⟨30,30,0⟩)) (.fork .one 5 (.leaf ⟨9,9,0⟩) (.fork .four 2 (.leaf ⟨33,33,0⟩) (.fork .two 5 (.leaf ⟨24,24,0⟩) (.leaf ⟨22,22,0⟩)))))) (.fork .two 5 (.leaf ⟨24,24,0⟩) (.leaf ⟨22,22,0⟩))))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨31,31,0⟩)))) (.fork .one 5 (.leaf ⟨39,39,0⟩) (.fork .three 3 (.fork .two 4 (.fork .five 2 (.fork .two 2 (.leaf ⟨6,6,0⟩) (.fork .four 2 (.leaf ⟨40,40,0⟩) (.fork .two 3 (.fork .eight 1 (.leaf ⟨36,37,37⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨34,34,0⟩)))) (.leaf ⟨34,34,0⟩)) (.leaf ⟨14,14,0⟩)) (.leaf ⟨31,31,0⟩)))) (.leaf ⟨10,10,0⟩))) (.leaf ⟨31,31,0⟩)) (.leaf ⟨10,10,0⟩)))) (.leaf ⟨10,10,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨16,16,0⟩) (.fork .five 1 (.leaf ⟨7,7,0⟩) (.fork .six 1 (.leaf ⟨15,15,0⟩) (.fork .seven 1 (.leaf ⟨16,16,0⟩) (.fork .four 2 (.leaf ⟨32,32,0⟩) (.fork .four 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨23,23,0⟩)) (.leaf ⟨11,11,0⟩))))))) (.leaf ⟨11,11,0⟩)]

theorem passes34 : screen (selection refs34) case34 trees34 := by decide +kernel

#print axioms passes34

def case35 : Point := ⟨⟨true,false⟩,⟨2,8⟩,0⟩
def refs35 : List ℕ := [
  0,17,34,37,225,230,232,235,236,238,241,242,243,244,245,246,247,248,249,250,
  251,261,267,269,270,469]
def trees35 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .two 2 (.fork .three 1 (.leaf ⟨21,21,0⟩) (.fork .one 2 (.leaf ⟨3,3,0⟩) (.fork .one 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨15,15,0⟩)))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨5,5,0⟩),
  .fork .three 1 (.leaf ⟨22,22,0⟩) (.leaf ⟨16,16,0⟩),
  .fork .four 0 (.leaf ⟨9,9,0⟩) (.leaf ⟨17,17,0⟩),
  .fork .five 3 (.fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨25,25,0⟩) (.fork .three 1 (.leaf ⟨4,4,0⟩) (.fork .three 5 (.fork .four 1 (.leaf ⟨18,18,0⟩) (.fork .seven 1 (.fork .three 2 (.leaf ⟨6,6,0⟩) (.fork .five 1 (.leaf ⟨23,23,0⟩) (.fork .two 5 (.leaf ⟨20,20,0⟩) (.fork .three 3 (.leaf ⟨2,2,0⟩) (.leaf ⟨24,24,0⟩))))) (.fork .two 3 (.fork .three 2 (.leaf ⟨10,10,0⟩) (.leaf ⟨24,24,0⟩)) (.leaf ⟨24,24,0⟩)))) (.leaf ⟨24,24,0⟩))))) (.leaf ⟨7,7,0⟩)) (.leaf ⟨24,24,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨12,12,0⟩) (.fork .six 1 (.leaf ⟨11,11,0⟩) (.fork .seven 1 (.leaf ⟨12,12,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨13,13,0⟩) (.leaf ⟨19,19,0⟩)) (.leaf ⟨8,8,0⟩))))) (.leaf ⟨8,8,0⟩)]

theorem passes35 : screen (selection refs35) case35 trees35 := by decide +kernel

#print axioms passes35

def case37 : Point := ⟨⟨true,false⟩,⟨3,3⟩,19⟩
def refs37 : List ℕ := [
  1,17,32,33,34,35,36,37,38,39,40,51,220,221,222,223,224,226,227,228,
  229,232,233,235,236,238,239,240,241,242,243,244,253,254,255,256,272,469]
def trees37 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .four 1 (.leaf ⟨19,19,0⟩) (.fork .one 4 (.leaf ⟨7,7,0⟩) (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨32,33,38⟩) (.leaf ⟨20,20,0⟩)) (.leaf ⟨15,15,0⟩)) (.leaf ⟨34,34,0⟩)) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨8,8,0⟩),
  .fork .two 2 (.fork .four 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨35,35,0⟩)) (.leaf ⟨10,10,0⟩),
  .fork .four 1 (.leaf ⟨25,25,0⟩) (.leaf ⟨16,16,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨21,21,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .three 4 (.fork .six 2 (.fork .five 3 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .one 2 (.leaf ⟨11,11,0⟩) (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .six 1 (.fork .one 4 (.leaf ⟨22,22,0⟩) (.fork .four 1 (.leaf ⟨26,26,0⟩) (.fork .three 2 (.leaf ⟨21,21,0⟩) (.fork .one 5 (.leaf ⟨22,22,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨26,26,0⟩) (.leaf ⟨12,12,0⟩)) (.fork .two 5 (.fork .four 2 (.leaf ⟨2,2,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨4,4,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩))))))) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)))))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)) (.fork .one 4 (.leaf ⟨37,37,0⟩) (.fork .four 3 (.fork .three 3 (.fork .one 5 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨28,28,0⟩) (.leaf ⟨27,27,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨28,28,0⟩))) (.leaf ⟨13,13,0⟩)) (.leaf ⟨23,23,0⟩)))) (.leaf ⟨23,23,0⟩)) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩))) (.leaf ⟨23,23,0⟩),
  .fork .seven 2 (.fork .five 1 (.leaf ⟨18,18,0⟩) (.fork .six 1 (.leaf ⟨29,29,0⟩) (.fork .seven 1 (.leaf ⟨30,30,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨36,36,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨14,14,0⟩) (.leaf ⟨31,31,0⟩)) (.leaf ⟨6,6,0⟩))) (.leaf ⟨24,24,0⟩))))) (.leaf ⟨24,24,0⟩)]

theorem passes37 : screen (selection refs37) case37 trees37 := by decide +kernel

#print axioms passes37

def case38 : Point := ⟨⟨true,false⟩,⟨3,4⟩,17⟩
def refs38 : List ℕ := [
  1,17,32,33,34,35,36,37,38,39,40,43,45,50,51,221,222,223,224,226,
  227,228,229,230,232,233,234,235,236,238,239,240,241,243,244,252,253,254,255,256,
  257,258,269,272,275,282,469]
def trees38 : List Tree := [
  .fork .three 1 (.fringe 1 ⟨12,12,0⟩ ⟨0,0,0⟩) (.leaf ⟨35,35,0⟩),
  .fork .two 3 (.fork .four 1 (.leaf ⟨21,21,0⟩) (.fork .one 4 (.leaf ⟨7,7,0⟩) (.fork .four 2 (.fork .five 0 (.leaf ⟨45,45,0⟩) (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.fork .six 0 (.fork .five 1 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .five 1 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩))))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .eight 0 (.fork .six 1 (.fork .five 1 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .six 1 (.fork .five 1 (.fork .nine 0 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))) (.fork .ten 0 (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))) (.fork .three 2 (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.leaf ⟨36,37,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨38,38,0⟩)) (.fork .neg 5 (.leaf ⟨36,44,37⟩) (.leaf ⟨23,23,0⟩))) (.fork .neg 5 (.leaf ⟨7,7,0⟩) (.leaf ⟨23,23,0⟩))))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩)))))) (.fork .neg 5 (.leaf ⟨22,22,0⟩) (.fork .two 2 (.fork .one 5 (.leaf ⟨17,17,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨23,23,0⟩))))) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨23,23,0⟩),
  .fork .two 2 (.fork .four 1 (.leaf ⟨9,9,0⟩) (.leaf ⟨39,39,0⟩)) (.leaf ⟨10,10,0⟩),
  .fork .four 2 (.fork .four 1 (.leaf ⟨29,29,0⟩) (.fork .three 2 (.leaf ⟨40,40,0⟩) (.fork .two 3 (.leaf ⟨41,41,0⟩) (.leaf ⟨11,11,0⟩)))) (.leaf ⟨18,18,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨24,24,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .three 4 (.fork .six 2 (.fork .five 3 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .one 4 (.leaf ⟨13,13,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨24,24,0⟩) (.fork .one 5 (.leaf ⟨13,13,0⟩) (.leaf ⟨31,31,0⟩))) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .one 2 (.leaf ⟨14,14,0⟩) (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨24,24,0⟩) (.leaf ⟨31,31,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .six 1 (.fork .one 4 (.leaf ⟨25,25,0⟩) (.fork .four 1 (.leaf ⟨30,30,0⟩) (.fork .three 2 (.leaf ⟨24,24,0⟩) (.fork .one 5 (.leaf ⟨25,25,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨30,30,0⟩) (.fork .two 3 (.leaf ⟨26,26,0⟩) (.leaf ⟨42,42,0⟩))) (.fork .two 5 (.fork .four 2 (.leaf ⟨2,2,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨4,4,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩))))))) (.fork .three 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨24,24,0⟩) (.leaf ⟨31,31,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)))))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)) (.fork .one 4 (.leaf ⟨46,46,0⟩) (.fork .four 3 (.fork .three 3 (.fork .one 5 (.leaf ⟨14,14,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨32,32,0⟩) (.leaf ⟨31,31,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨32,32,0⟩))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨27,27,0⟩)) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩))) (.leaf ⟨27,27,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨33,33,0⟩) (.fork .five 1 (.leaf ⟨20,20,0⟩) (.fork .seven 1 (.leaf ⟨33,33,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨43,43,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨16,16,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨6,6,0⟩))) (.leaf ⟨28,28,0⟩))))) (.leaf ⟨28,28,0⟩)]

theorem passes38 : screen (selection refs38) case38 trees38 := by decide +kernel

#print axioms passes38

def case39 : Point := ⟨⟨true,false⟩,⟨3,5⟩,15⟩
def refs39 : List ℕ := [
  1,17,32,33,34,35,36,37,39,50,222,223,224,225,226,227,228,229,230,231,
  232,233,235,236,238,239,240,241,242,243,244,253,254,255,269,270,272,277,469,470]
def trees39 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .four 1 (.leaf ⟨16,16,0⟩) (.fork .one 4 (.leaf ⟨7,7,0⟩) (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨31,32,37⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨11,11,0⟩)) (.leaf ⟨33,33,0⟩)) (.leaf ⟨18,18,0⟩)))) (.leaf ⟨18,18,0⟩),
  .fork .four 1 (.leaf ⟨8,8,0⟩) (.leaf ⟨19,19,0⟩),
  .fork .four 1 (.leaf ⟨24,24,0⟩) (.leaf ⟨12,12,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨38,38,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨13,13,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .three 4 (.fork .six 2 (.fork .five 3 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .one 4 (.leaf ⟨9,9,0⟩) (.fork .two 3 (.fork .three 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨26,26,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .one 3 (.leaf ⟨38,38,0⟩) (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .one 4 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.fork .two 3 (.fork .three 2 (.leaf ⟨20,20,0⟩) (.leaf ⟨37,37,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)))) (.fork .four 1 (.leaf ⟨25,25,0⟩) (.fork .three 2 (.leaf ⟨20,20,0⟩) (.fork .six 1 (.fork .one 5 (.leaf ⟨21,21,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨25,25,0⟩) (.leaf ⟨34,34,0⟩)) (.fork .two 5 (.fork .four 2 (.leaf ⟨2,2,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨4,4,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨3,3,0⟩)) (.leaf ⟨4,4,0⟩))) (.leaf ⟨4,4,0⟩)))) (.fork .three 3 (.fork .two 3 (.leaf ⟨37,37,0⟩) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)))))))) (.leaf ⟨4,4,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩)) (.fork .one 5 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.fork .two 3 (.fork .four 2 (.leaf ⟨39,39,0⟩) (.leaf ⟨14,14,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨22,22,0⟩))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨22,22,0⟩)))) (.leaf ⟨22,22,0⟩),
  .fork .seven 2 (.fork .five 1 (.leaf ⟨15,15,0⟩) (.fork .six 1 (.leaf ⟨28,28,0⟩) (.fork .seven 1 (.leaf ⟨29,29,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨36,36,0⟩) (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨10,10,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨36,36,0⟩))) (.leaf ⟨23,23,0⟩))))) (.leaf ⟨23,23,0⟩)]

theorem passes39 : screen (selection refs39) case39 trees39 := by decide +kernel

#print axioms passes39

end Erdos151.Cap21.Limit.Sorted
