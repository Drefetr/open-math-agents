import SortedCatalog

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def case120 : Point := ⟨⟨true,true⟩,⟨9,9⟩,0⟩
def refs120 : List ℕ := [
  0,17,52,57,58,59,99,104,126,132,144,146,251,270,344,347,358,359,371,374,
  375,377,379,394,420,441,444,452,453,458,459,463]
def trees120 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨3,3,0⟩,
  .leaf ⟨4,4,0⟩,
  .leaf ⟨5,5,0⟩,
  .fork .five 3 (.fork .five 1 (.fork .four 1 (.leaf ⟨15,15,0⟩) (.fringe 1 ⟨2,2,0⟩ ⟨25,25,0⟩)) (.fork .two 4 (.fork .eight 1 (.fork .eight 0 (.leaf ⟨21,21,0⟩) (.fork .six 1 (.leaf ⟨12,12,0⟩) (.leaf ⟨29,29,0⟩))) (.leaf ⟨29,29,0⟩)) (.fork .three 4 (.fork .six 0 (.leaf ⟨1,1,0⟩) (.leaf ⟨30,30,0⟩)) (.leaf ⟨13,13,0⟩)))) (.leaf ⟨13,13,0⟩),
  .leaf ⟨6,6,0⟩,
  .fork .six 2 (.fork .seven 0 (.leaf ⟨24,24,0⟩) (.fork .eight 1 (.fork .five 1 (.leaf ⟨26,16,38⟩) (.fork .four 2 (.fork .one 3 (.leaf ⟨9,9,0⟩) (.fork .six 1 (.leaf ⟨17,17,0⟩) (.fork .two 3 (.leaf ⟨31,10,37⟩) (.leaf ⟨27,27,0⟩)))) (.leaf ⟨28,28,0⟩))) (.leaf ⟨11,11,0⟩))) (.leaf ⟨11,11,0⟩),
  .fork .nine 0 (.leaf ⟨20,20,0⟩) (.fork .seven 2 (.fork .six 1 (.leaf ⟨18,18,0⟩) (.fork .five 3 (.fork .seven 1 (.leaf ⟨7,7,0⟩) (.fork .four 3 (.fork .three 2 (.leaf ⟨23,23,0⟩) (.fork .eight 1 (.leaf ⟨19,19,0⟩) (.fork .ten 1 (.leaf ⟨14,14,0⟩) (.leaf ⟨8,8,0⟩)))) (.leaf ⟨22,22,0⟩))) (.leaf ⟨22,22,0⟩))) (.leaf ⟨22,22,0⟩))]

theorem passes120 : screen (selection refs120) case120 trees120 := by decide +kernel

#print axioms passes120

def case121 : Point := ⟨⟨true,true⟩,⟨9,10⟩,0⟩
def refs121 : List ℕ := [
  0,57,58,59,99,104,130,138,146,270,344,347,352,359,375,377,379,381,392,394,
  420,441,448,449,453]
def trees121 : List Tree := [
  .leaf ⟨0,0,0⟩,
  .leaf ⟨1,1,0⟩,
  .leaf ⟨2,2,0⟩,
  .leaf ⟨3,3,0⟩,
  .fork .eight 1 (.fork .five 2 (.fork .four 1 (.leaf ⟨11,11,0⟩) (.fork .five 1 (.leaf ⟨21,21,0⟩) (.fork .four 2 (.fork .eight 0 (.leaf ⟨15,15,0⟩) (.fork .two 2 (.leaf ⟨12,12,0⟩) (.leaf ⟨22,22,0⟩))) (.leaf ⟨23,23,0⟩)))) (.leaf ⟨23,23,0⟩)) (.fork .two 2 (.leaf ⟨6,6,0⟩) (.leaf ⟨9,9,0⟩)),
  .leaf ⟨4,4,0⟩,
  .fork .six 2 (.fork .seven 0 (.leaf ⟨20,20,0⟩) (.fork .eight 1 (.fork .four 2 (.fork .six 1 (.leaf ⟨13,13,0⟩) (.leaf ⟨7,18,38⟩)) (.leaf ⟨24,24,0⟩)) (.leaf ⟨8,8,0⟩))) (.leaf ⟨8,8,0⟩),
  .fork .nine 0 (.leaf ⟨14,14,0⟩) (.fork .seven 2 (.fork .seven 1 (.leaf ⟨5,5,0⟩) (.fork .five 2 (.fork .three 2 (.leaf ⟨19,19,0⟩) (.fork .nine 1 (.fork .three 3 (.leaf ⟨10,10,0⟩) (.leaf ⟨17,17,0⟩)) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩))) (.leaf ⟨16,16,0⟩))]

theorem passes121 : screen (selection refs121) case121 trees121 := by decide +kernel

#print axioms passes121

end Erdos151.Cap21.Limit.Sorted
