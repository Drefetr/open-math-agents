import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge16 : Charge := ⟨0,1299419411,-204829210,0,0,0,-3⟩

theorem signed16 : checkPre plan16 charge16 inputs := by decide +kernel

def charge17 : Charge := ⟨683930374,0,598473692,0,0,0,0⟩

theorem signed17 : checkPre plan17 charge17 inputs := by decide +kernel

def charge18 : Charge := ⟨0,-1017821027,0,0,0,0,1017821027⟩

theorem signed18 : checkPre plan18 charge18 inputs := by decide +kernel

def charge19 : Charge := ⟨0,407745208,-854961762,0,0,0,447216554⟩

theorem signed19 : checkPre plan19 charge19 inputs := by decide +kernel

#print axioms signed16
end Erdos151.Cap21.Limit.StepFour
