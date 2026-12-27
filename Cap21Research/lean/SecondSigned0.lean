import SecondPlans
import SecondVector

namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge0 : Charge := ⟨5,0,0⟩

theorem signed0 : checkPre plan0 charge0 inputs := by decide +kernel

def charge1 : Charge := ⟨5,-209011562,209011562⟩

theorem signed1 : checkPre plan1 charge1 inputs := by decide +kernel

def charge2 : Charge := ⟨5,669431850,0⟩

theorem signed2 : checkPre plan2 charge2 inputs := by decide +kernel

def charge3 : Charge := ⟨5,-124725778,124725778⟩

theorem signed3 : checkPre plan3 charge3 inputs := by decide +kernel

#print axioms signed0
end Erdos151.Cap21.Limit.StepTwo
