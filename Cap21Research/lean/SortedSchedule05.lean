import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case29 : Point := ⟨⟨true,false⟩,⟨2,2⟩,19⟩
def refs29 : List ℕ := [
  1,10,17,23,24,26,27,28,29,30,32,33,34,35,36,38,42,43,44,45,
  51,148,161,218,219,220,221,222,224,226,227,229,230,232,233,235,236,238,239,240,
  241,243,244,252,253,272,282,469]
def trees29 : List Tree := [
  .fork .three 1 (.fringe 1 ⟨19,19,0⟩ ⟨0,0,0⟩) (.leaf ⟨43,43,0⟩),
  .fork .two 3 (.fork .four 1 (.leaf ⟨3,3,0⟩) (.fork .one 4 (.leaf ⟨4,4,0⟩) (.fork .four 2 (.fork .five 0 (.leaf ⟨46,46,0⟩) (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.fork .six 0 (.fork .five 1 (.fork .neg 5 (.leaf ⟨44,5,38⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))) (.fork .five 1 (.fork .neg 5 (.leaf ⟨44,5,38⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))) (.fork .eight 0 (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨44,5,38⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))) (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨44,5,38⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩)))))) (.fork .neg 5 (.leaf ⟨31,31,0⟩) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨32,32,0⟩))))) (.leaf ⟨15,15,0⟩)))) (.leaf ⟨32,32,0⟩),
  .fork .two 2 (.fork .four 1 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨9,9,0⟩),
  .fork .four 2 (.fork .four 1 (.leaf ⟨37,37,0⟩) (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .two 3 (.fork .one 5 (.leaf ⟨24,24,0⟩) (.leaf ⟨16,16,0⟩)) (.leaf ⟨17,17,0⟩)))) (.leaf ⟨28,28,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨2,2,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨21,21,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .five 3 (.fork .three 5 (.fork .zero 2 (.leaf ⟨22,22,0⟩) (.fork .seven 0 (.fork .six 1 (.leaf ⟨2,2,0⟩) (.fork .three 2 (.leaf ⟨33,33,0⟩) (.fork .three 4 (.fork .three 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨1,1,0⟩) (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨12,12,0⟩))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨13,13,0⟩)))) (.fork .one 2 (.leaf ⟨20,20,0⟩) (.fork .eight 0 (.fork .six 1 (.leaf ⟨2,2,0⟩) (.fork .one 3 (.leaf ⟨20,20,0⟩) (.fork .three 4 (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨33,33,0⟩) (.fork .one 5 (.leaf ⟨1,1,0⟩) (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨12,12,0⟩)))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨13,13,0⟩)))) (.fork .six 1 (.fork .one 4 (.leaf ⟨34,34,0⟩) (.fork .three 4 (.fork .four 1 (.leaf ⟨38,38,0⟩) (.fork .three 2 (.leaf ⟨33,33,0⟩) (.fork .two 5 (.fork .five 1 (.fork .four 2 (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨10,10,0⟩)) (.leaf ⟨25,25,0⟩)) (.fork .one 5 (.leaf ⟨34,34,0⟩) (.fork .three 3 (.fork .five 2 (.fork .four 2 (.leaf ⟨10,10,0⟩) (.fork .two 3 (.leaf ⟨11,11,0⟩) (.leaf ⟨12,12,0⟩))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨2,2,0⟩)))) (.leaf ⟨2,2,0⟩)))) (.leaf ⟨2,2,0⟩))) (.fork .one 3 (.leaf ⟨20,20,0⟩) (.fork .three 4 (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨33,33,0⟩) (.fork .one 5 (.leaf ⟨1,1,0⟩) (.fork .two 3 (.leaf ⟨39,39,0⟩) (.leaf ⟨12,12,0⟩)))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨13,13,0⟩)) (.leaf ⟨13,13,0⟩)))))))) (.leaf ⟨13,13,0⟩)) (.leaf ⟨13,13,0⟩)) (.fork .one 4 (.leaf ⟨47,47,0⟩) (.fork .four 3 (.fork .three 3 (.fork .two 3 (.fork .four 2 (.fork .one 5 (.leaf ⟨20,20,0⟩) (.fork .three 2 (.leaf ⟨40,40,0⟩) (.leaf ⟨39,39,0⟩))) (.leaf ⟨29,29,0⟩)) (.leaf ⟨40,40,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩))) (.leaf ⟨35,35,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨41,41,0⟩) (.fork .five 1 (.leaf ⟨30,30,0⟩) (.fork .seven 1 (.leaf ⟨41,41,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨45,45,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨27,27,0⟩) (.leaf ⟨42,42,0⟩)) (.leaf ⟨14,14,0⟩))) (.leaf ⟨36,36,0⟩))))) (.leaf ⟨36,36,0⟩)]

theorem passes29 : screen (selection refs29) case29 trees29 := by decide +kernel

#print axioms passes29

def case30 : Point := ⟨⟨true,false⟩,⟨2,3⟩,19⟩
def refs30 : List ℕ := [
  1,17,23,24,28,32,33,34,35,36,40,51,161,177,220,221,222,223,224,226,
  227,229,230,232,233,235,236,237,238,239,240,241,242,243,244,253,254,256,272,469]
def trees30 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .four 1 (.leaf ⟨2,2,0⟩) (.fork .one 4 (.leaf ⟨3,3,0⟩) (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨35,36,38⟩) (.leaf ⟨21,21,0⟩)) (.leaf ⟨17,17,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨22,22,0⟩)))) (.leaf ⟨22,22,0⟩),
  .fork .two 2 (.fork .four 1 (.leaf ⟨4,4,0⟩) (.leaf ⟨37,37,0⟩)) (.leaf ⟨10,10,0⟩),
  .fork .four 1 (.leaf ⟨28,28,0⟩) (.leaf ⟨18,18,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨23,23,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .three 4 (.fork .six 2 (.fork .five 3 (.fork .zero 2 (.leaf ⟨12,12,0⟩) (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩))) (.fork .one 2 (.leaf ⟨11,11,0⟩) (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩))) (.fork .six 1 (.fork .one 4 (.leaf ⟨24,24,0⟩) (.fork .four 1 (.leaf ⟨29,29,0⟩) (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .one 5 (.leaf ⟨24,24,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨29,29,0⟩) (.leaf ⟨14,14,0⟩)) (.fork .two 5 (.fork .four 2 (.leaf ⟨5,5,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨6,6,0⟩) (.leaf ⟨7,7,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨7,7,0⟩))) (.leaf ⟨7,7,0⟩))))))) (.fork .three 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨7,7,0⟩) (.leaf ⟨8,8,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩))))))) (.leaf ⟨7,7,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨8,8,0⟩)) (.fork .one 4 (.leaf ⟨39,39,0⟩) (.fork .four 3 (.fork .three 3 (.fork .one 5 (.leaf ⟨11,11,0⟩) (.fork .two 3 (.fork .four 2 (.fork .three 2 (.leaf ⟨31,31,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨19,19,0⟩)) (.leaf ⟨31,31,0⟩))) (.leaf ⟨15,15,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨13,13,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩),
  .fork .seven 2 (.fork .five 1 (.leaf ⟨20,20,0⟩) (.fork .six 1 (.leaf ⟨32,32,0⟩) (.fork .seven 1 (.leaf ⟨33,33,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.fork .two 3 (.leaf ⟨16,16,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨9,9,0⟩))) (.leaf ⟨26,26,0⟩))))) (.leaf ⟨26,26,0⟩)]

theorem passes30 : screen (selection refs30) case30 trees30 := by decide +kernel

#print axioms passes30

def case31 : Point := ⟨⟨true,false⟩,⟨2,4⟩,16⟩
def refs31 : List ℕ := [
  1,17,28,32,33,34,35,36,37,50,161,177,221,222,223,224,226,227,228,229,
  230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,253,254,269,272,469,
  470]
def trees31 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .four 1 (.leaf ⟨18,18,0⟩) (.fork .one 4 (.leaf ⟨8,8,0⟩) (.fork .two 2 (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨35,36,37⟩) (.leaf ⟨19,19,0⟩)) (.leaf ⟨14,14,0⟩)) (.leaf ⟨27,27,0⟩)) (.leaf ⟨20,20,0⟩)))) (.leaf ⟨20,20,0⟩),
  .fork .four 1 (.leaf ⟨2,2,0⟩) (.leaf ⟨21,21,0⟩),
  .fork .four 1 (.leaf ⟨28,28,0⟩) (.leaf ⟨15,15,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .six 3 (.fork .three 1 (.leaf ⟨22,22,0⟩) (.fork .five 4 (.fork .four 5 (.fork .seven 1 (.fork .five 3 (.fork .three 5 (.fork .zero 2 (.leaf ⟨10,10,0⟩) (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .three 4 (.fork .five 2 (.fork .three 3 (.fork .four 2 (.fork .one 4 (.leaf ⟨9,9,0⟩) (.fork .two 3 (.fork .one 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)))) (.fork .one 3 (.leaf ⟨39,39,0⟩) (.fork .four 4 (.fork .three 4 (.fork .six 2 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 3 (.fork .two 3 (.fork .one 4 (.leaf ⟨39,39,0⟩) (.fork .four 2 (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .one 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩))) (.leaf ⟨5,5,0⟩))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩))) (.fork .six 1 (.fork .one 4 (.leaf ⟨23,23,0⟩) (.fork .four 1 (.leaf ⟨29,29,0⟩) (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .one 5 (.leaf ⟨23,23,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨29,29,0⟩) (.fork .two 3 (.leaf ⟨24,24,0⟩) (.leaf ⟨37,37,0⟩))) (.fork .two 5 (.fork .four 2 (.leaf ⟨3,3,0⟩) (.fork .two 4 (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨4,4,0⟩)) (.leaf ⟨5,5,0⟩))) (.leaf ⟨5,5,0⟩))))))) (.fork .three 3 (.fork .two 3 (.fork .one 4 (.leaf ⟨39,39,0⟩) (.fork .four 2 (.fork .three 2 (.leaf ⟨22,22,0⟩) (.fork .one 5 (.leaf ⟨9,9,0⟩) (.leaf ⟨30,30,0⟩))) (.leaf ⟨5,5,0⟩))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨25,25,0⟩))))) (.leaf ⟨6,6,0⟩)) (.leaf ⟨6,6,0⟩)) (.fork .one 4 (.leaf ⟨39,39,0⟩) (.fork .four 3 (.fork .three 3 (.fork .one 5 (.leaf ⟨39,39,0⟩) (.fork .two 3 (.fork .four 2 (.leaf ⟨40,40,0⟩) (.leaf ⟨16,16,0⟩)) (.leaf ⟨31,31,0⟩))) (.leaf ⟨12,12,0⟩)) (.leaf ⟨25,25,0⟩)))) (.leaf ⟨25,25,0⟩)) (.leaf ⟨11,11,0⟩))) (.leaf ⟨25,25,0⟩))) (.leaf ⟨25,25,0⟩),
  .fork .seven 2 (.fork .five 1 (.leaf ⟨17,17,0⟩) (.fork .six 1 (.leaf ⟨32,32,0⟩) (.fork .seven 1 (.leaf ⟨33,33,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨38,38,0⟩) (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨13,13,0⟩) (.leaf ⟨34,34,0⟩)) (.leaf ⟨7,7,0⟩)) (.leaf ⟨38,38,0⟩))) (.leaf ⟨26,26,0⟩))))) (.leaf ⟨26,26,0⟩)]

theorem passes31 : screen (selection refs31) case31 trees31 := by decide +kernel

#print axioms passes31

def case32 : Point := ⟨⟨true,false⟩,⟨2,5⟩,13⟩
def refs32 : List ℕ := [
  1,17,24,32,33,34,35,39,177,222,223,224,225,226,227,228,229,230,231,232,
  233,235,236,237,238,239,241,242,243,244,245,253,254,266,269,270,272,276,277,282,
  469,470]
def trees32 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .fork .two 3 (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fork .one 3 (.leaf ⟨2,2,0⟩) (.fork .five 2 (.fork .five 0 (.leaf ⟨39,39,0⟩) (.fork .neg 4 (.leaf ⟨16,16,0⟩) (.fork .two 2 (.fork .one 4 (.leaf ⟨30,30,0⟩) (.fork .one 5 (.fork .neg 5 (.fork .five 1 (.leaf ⟨31,32,37⟩) (.leaf ⟨16,16,0⟩)) (.leaf ⟨10,10,0⟩)) (.leaf ⟨23,23,0⟩))) (.leaf ⟨17,17,0⟩)))) (.leaf ⟨33,33,0⟩)))) (.leaf ⟨17,17,0⟩),
  .fork .four 1 (.leaf ⟨7,7,0⟩) (.leaf ⟨18,18,0⟩),
  .fork .four 1 (.leaf ⟨24,24,0⟩) (.leaf ⟨11,11,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.fork .one 2 (.leaf ⟨40,40,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨12,12,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .five 3 (.fork .seven 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.fork .six 2 (.fork .three 3 (.leaf ⟨5,5,0⟩) (.fork .two 4 (.leaf ⟨6,6,0⟩) (.leaf ⟨6,6,0⟩))) (.leaf ⟨5,5,0⟩))))) (.fork .one 3 (.leaf ⟨40,40,0⟩) (.fork .four 4 (.fork .three 4 (.fork .six 2 (.fork .eight 0 (.fork .six 1 (.leaf ⟨1,1,0⟩) (.fork .one 4 (.leaf ⟨40,40,0⟩) (.fork .three 3 (.fork .two 3 (.fork .three 2 (.leaf ⟨19,19,0⟩) (.leaf ⟨38,38,0⟩)) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)))) (.fork .four 1 (.leaf ⟨25,25,0⟩) (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .six 1 (.fork .one 5 (.leaf ⟨20,20,0⟩) (.fork .five 1 (.fork .four 2 (.leaf ⟨25,25,0⟩) (.leaf ⟨34,34,0⟩)) (.fork .two 5 (.fork .four 3 (.fork .five 2 (.fork .nine 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨37,37,0⟩)) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .ten 0 (.fork .four 2 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨37,37,0⟩)) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨5,5,0⟩))) (.fork .four 2 (.fork .two 3 (.leaf ⟨3,3,0⟩) (.leaf ⟨37,37,0⟩)) (.fork .two 4 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨38,38,0⟩)) (.leaf ⟨5,5,0⟩))))) (.fork .two 4 (.leaf ⟨38,38,0⟩) (.leaf ⟨5,5,0⟩))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨5,5,0⟩)))) (.fork .three 3 (.fork .two 3 (.leaf ⟨38,38,0⟩) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)))))) (.leaf ⟨5,5,0⟩)) (.leaf ⟨6,6,0⟩)) (.leaf ⟨21,21,0⟩)))) (.leaf ⟨5,5,0⟩)) (.fork .one 5 (.leaf ⟨40,40,0⟩) (.fork .three 3 (.fork .two 3 (.fork .four 2 (.leaf ⟨41,41,0⟩) (.leaf ⟨13,13,0⟩)) (.leaf ⟨26,26,0⟩)) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨8,8,0⟩))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨21,21,0⟩)))) (.leaf ⟨21,21,0⟩),
  .fork .seven 2 (.fork .five 1 (.leaf ⟨14,14,0⟩) (.fork .six 1 (.leaf ⟨27,27,0⟩) (.fork .seven 1 (.leaf ⟨28,28,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨36,36,0⟩) (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨9,9,0⟩) (.leaf ⟨29,29,0⟩)) (.leaf ⟨22,22,0⟩)) (.leaf ⟨36,36,0⟩))) (.leaf ⟨22,22,0⟩))))) (.leaf ⟨22,22,0⟩)]

theorem passes32 : screen (selection refs32) case32 trees32 := by decide +kernel

#print axioms passes32

def case33 : Point := ⟨⟨true,false⟩,⟨2,6⟩,7⟩
def refs33 : List ℕ := [
  17,34,35,37,222,225,226,227,230,232,233,235,236,238,239,241,243,244,245,246,
  247,248,249,250,251,259,260,261,262,263,264,265,266,267,269,270,272,276,277,280,
  282,468,469,470]
def trees33 : List Tree := [
  .fork .three 1 (.leaf ⟨25,25,0⟩) (.leaf ⟨26,26,0⟩),
  .fork .two 3 (.fork .three 1 (.leaf ⟨27,27,0⟩) (.fork .four 1 (.leaf ⟨28,28,0⟩) (.fork .one 3 (.leaf ⟨3,3,0⟩) (.fork .five 2 (.fork .zero 4 (.leaf ⟨39,39,0⟩) (.fork .one 4 (.leaf ⟨18,18,0⟩) (.fork .five 0 (.leaf ⟨40,40,0⟩) (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.fork .six 0 (.fork .five 1 (.fork .neg 5 (.leaf ⟨29,29,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.fork .two 2 (.leaf ⟨30,31,37⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))) (.fork .five 1 (.fork .neg 5 (.leaf ⟨29,29,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.fork .two 2 (.leaf ⟨30,31,37⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩))))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))) (.fork .eight 0 (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨29,29,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.fork .two 2 (.leaf ⟨30,31,37⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))) (.fork .six 1 (.fork .five 1 (.fork .neg 5 (.leaf ⟨29,29,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.fork .two 2 (.leaf ⟨30,31,37⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩)))))) (.fork .three 2 (.leaf ⟨32,32,0⟩) (.fork .one 5 (.leaf ⟨18,18,0⟩) (.leaf ⟨19,19,0⟩))))))) (.leaf ⟨32,32,0⟩))))) (.leaf ⟨8,8,0⟩),
  .fork .four 1 (.leaf ⟨33,33,0⟩) (.leaf ⟨20,20,0⟩),
  .fork .four 1 (.leaf ⟨13,13,0⟩) (.leaf ⟨21,21,0⟩),
  .fork .seven 2 (.fork .six 0 (.leaf ⟨0,0,0⟩) (.fork .one 2 (.leaf ⟨42,42,0⟩) (.fork .six 3 (.fork .three 5 (.fork .three 1 (.leaf ⟨5,5,0⟩) (.fork .five 4 (.fork .seven 1 (.fork .seven 0 (.fork .six 1 (.leaf ⟨0,0,0⟩) (.fork .three 4 (.fork .four 3 (.fork .three 2 (.leaf ⟨9,9,0⟩) (.fork .two 3 (.leaf ⟨38,38,0⟩) (.fork .five 2 (.fork .four 2 (.leaf ⟨22,22,0⟩) (.fork .two 4 (.leaf ⟨24,24,0⟩) (.leaf ⟨1,1,0⟩))) (.leaf ⟨22,22,0⟩)))) (.leaf ⟨1,1,0⟩)) (.leaf ⟨2,2,0⟩))) (.fork .one 3 (.leaf ⟨42,42,0⟩) (.fork .three 4 (.fork .five 3 (.fork .eight 0 (.fork .six 1 (.leaf ⟨0,0,0⟩) (.fork .one 4 (.leaf ⟨42,42,0⟩) (.fork .four 3 (.fork .two 4 (.fork .four 2 (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨22,22,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨22,22,0⟩)) (.leaf ⟨1,1,0⟩)))) (.fork .four 1 (.leaf ⟨14,14,0⟩) (.fork .three 2 (.leaf ⟨9,9,0⟩) (.fork .six 1 (.fork .one 5 (.leaf ⟨10,10,0⟩) (.fork .four 2 (.leaf ⟨37,37,0⟩) (.fork .five 1 (.leaf ⟨34,34,0⟩) (.fork .two 5 (.fork .five 2 (.fork .four 3 (.fork .two 3 (.leaf ⟨38,38,0⟩) (.fork .three 3 (.leaf ⟨41,41,0⟩) (.fork .two 4 (.leaf ⟨38,38,0⟩) (.leaf ⟨2,2,0⟩)))) (.leaf ⟨24,24,0⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨1,1,0⟩))))) (.fork .one 4 (.leaf ⟨42,42,0⟩) (.fork .four 3 (.fork .two 4 (.fork .four 2 (.leaf ⟨22,22,0⟩) (.leaf ⟨24,24,0⟩)) (.leaf ⟨22,22,0⟩)) (.leaf ⟨1,1,0⟩))))))) (.leaf ⟨1,1,0⟩)) (.leaf ⟨35,35,0⟩)))) (.fork .one 5 (.leaf ⟨42,42,0⟩) (.fork .three 3 (.fork .two 3 (.fork .four 2 (.leaf ⟨43,43,0⟩) (.leaf ⟨6,6,0⟩)) (.leaf ⟨15,15,0⟩)) (.leaf ⟨35,35,0⟩)))) (.leaf ⟨11,11,0⟩))) (.leaf ⟨35,35,0⟩)) (.leaf ⟨11,11,0⟩)))) (.leaf ⟨11,11,0⟩),
  .fork .seven 2 (.fork .seven 0 (.leaf ⟨16,16,0⟩) (.fork .five 1 (.leaf ⟨7,7,0⟩) (.fork .seven 1 (.leaf ⟨16,16,0⟩) (.fork .four 3 (.fork .four 2 (.leaf ⟨36,36,0⟩) (.fork .five 2 (.fork .three 3 (.fork .two 3 (.leaf ⟨4,4,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨23,23,0⟩)) (.leaf ⟨36,36,0⟩))) (.leaf ⟨12,12,0⟩))))) (.leaf ⟨12,12,0⟩)]

theorem passes33 : screen (selection refs33) case33 trees33 := by decide +kernel

#print axioms passes33

end Erdos151.Cap21.Limit.Sorted
