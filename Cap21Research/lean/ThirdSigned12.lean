import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge48 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed48 : checkPre plan48 charge48 inputs := by decide +kernel

def charge49 : Charge := ⟨4,15,375517822,0,0,-3⟩

theorem signed49 : checkPre plan49 charge49 inputs := by decide +kernel

def charge50 : Charge := ⟨0,2,0,-473898758,0,473898758⟩

theorem signed50 : checkPre plan50 charge50 inputs := by decide +kernel

def charge51 : Charge := ⟨2,3,295774501,-719240569,0,423466068⟩

theorem signed51 : checkPre plan51 charge51 inputs := by decide +kernel

#print axioms signed48
end Erdos151.Cap21.Limit.StepThree
