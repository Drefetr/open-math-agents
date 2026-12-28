import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge52 : Charge := ⟨5480790,-527950525,0,0,0,0,522469735⟩

theorem signed52 : checkPre plan52 charge52 inputs := by decide +kernel

def charge53 : Charge := ⟨-415068639,193742007,0,0,0,0,415068622⟩

theorem signed53 : checkPre plan53 charge53 inputs := by decide +kernel

def charge54 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed54 : checkPre plan54 charge54 inputs := by decide +kernel

def charge55 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed55 : checkPre plan55 charge55 inputs := by decide +kernel

#print axioms signed52
end Erdos151.Cap21.Limit.StepSix
