import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge76 : Charge := ⟨223241874,0,238299802,0,0,0,0⟩

theorem signed76 : checkPre plan76 charge76 inputs := by decide +kernel

def charge77 : Charge := ⟨338028384,0,-280324228,0,0,0,0⟩

theorem signed77 : checkPre plan77 charge77 inputs := by decide +kernel

def charge78 : Charge := ⟨379946786,-648850488,344260522,-29041392,0,0,268903573⟩

theorem signed78 : checkPre plan78 charge78 inputs := by decide +kernel

def charge79 : Charge := ⟨0,-125320975,-420879594,0,0,0,546200569⟩

theorem signed79 : checkPre plan79 charge79 inputs := by decide +kernel

#print axioms signed76
end Erdos151.Cap21.Limit.StepFour
